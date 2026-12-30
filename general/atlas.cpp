// LinkStones, ordinary 8 by 8 board. C++17. No data files.
// The default run classifies every opening using the eight board symmetries.
// --literal-corner tests the corner and its replies with only component
// splitting and the isolated playable vertex test. No geometric rule is used.
// Use a 64-bit build. Equality in the memo table compares the full position.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint64_t;
constexpr Mask one(Mask x) { return x & (~x + 1); }
constexpr Mask near_cells(Mask x) {
    return (x << 8) | (x >> 8) | ((x << 1) & 0xfefefefefefefefeULL)
          | ((x >> 1) & 0x7f7f7f7f7f7f7f7fULL);
}
Mask square(int r, int c) { return Mask(1) << (8*(r-1) + c-1); }

struct Position {
    Mask w, b;
    Position play(Mask s) const {
        Mask d = w & near_cells(s);
        return {w ^ d, (b ^ s) | d};
    }
};

class Solver {
    // At a connected nonterminal cache entry w is nonempty. We store a
    // result bit in the least white bit of b, which is otherwise zero.
    static constexpr Mask slots = Mask(1) << 23;
    std::vector<Position> table;
    bool literal;
    std::uint64_t nodes = 0, choices = 0, hits = 0;

    static Mask normalize_supports(Mask w, Mask b) {
        Mask singles = 0, drop = 0;
        for (Mask y=b; y; y&=y-1) {
            Mask u=one(y), e=near_cells(u)&w;
            if (!(e & (e-1))) {
                if (singles & e) drop |= u;
                singles |= e;
            }
        }
        if (singles) {
            for (Mask y=b; y; y&=y-1) {
                Mask u=one(y), e=near_cells(u)&w;
                if ((e & (e-1)) && !(e & ~singles)) drop |= u;
            }
        }
        return b & ~drop;
    }

    bool connected(Mask w, Mask b) {
        if (!w || !b || (w & b)) throw std::logic_error("invalid component");
        if (!literal) {
            // Translate off empty leading rows, then reflect columns.
            while (!((w | b) & 255)) { w >>= 8; b >>= 8; }
            auto flip = [](Mask x) {
                constexpr Mask a=0x5555555555555555ULL;
                constexpr Mask c=0x3333333333333333ULL;
                constexpr Mask d=0x0f0f0f0f0f0f0f0fULL;
                x = ((x & a)<<1) | ((x>>1) & a);
                x = ((x & c)<<2) | ((x>>2) & c);
                return ((x & d)<<4) | ((x>>4) & d);
            };
            Mask v=flip(w), f=flip(b);
            if (v<w || (v==w && f<b)) { w=v; b=f; }
        }
        Mask h = w*0x84e759c9b7d16fb5ULL + b*0x87c37b91114253d5ULL;
        h ^= h>>31; h *= 0x8e7f3d7da9c5873bULL; h ^= h>>30;
        Mask i = h & (slots-1);
        while (table[i].w) {
            Position t=table[i];
            if (t.w==w && (t.b & ~w)==b) {
                ++hits;
                return (w & t.b)!=0;
            }
            i=(i+1)&(slots-1);
        }
        if (++nodes >= slots-1) throw std::runtime_error("increase table size");
        bool p = true;
        for (Mask s=b; s; s=(s-1)&b) {
            ++choices;
            if (losing(Position{w,b}.play(s))) { p=false; break; }
        }
        // The recursive calls can have filled the empty slot.
        while (table[i].w) i=(i+1)&(slots-1);
        table[i]={w,b | (p ? one(w) : 0)};
        return p;
    }

public:
    explicit Solver(bool raw) : table(slots), literal(raw) {}
    bool losing(Position x) {
        Mask w=x.w, b=x.b;
        if (!b) return true;
        Mask a=near_cells(w);
        if (b & ~a) return false;
        if (!literal) {
            Mask isolated=w & ~a;
            w ^= isolated;
            b &= ~near_cells(isolated);
            b = normalize_supports(w,b);
        }
        // Flood the graph after erasing edges between playable vertices.
        // Under selective play one winning component suffices to win.
        while (b) {
            Mask v=one(b);
            for (;;) {
                Mask next = v | (near_cells(v)&w) | (near_cells(v&w)&b);
                if (v==next) break;
                v=next;
            }
            if (!connected(v&w,v&b)) return false;
            b &= ~v; w &= ~v;
        }
        return true;
    }
    void stats() const {
        std::cout << "components=" << nodes << " hits=" << hits
                  << " candidate moves=" << choices << '\n';
    }
};

Position start(Mask first) {
    Mask b=near_cells(first);
    return {~(b|first),b};
}

void coordinates(Mask x) {
    for (int r=1;r<=8;++r) for (int c=1;c<=8;++c) {
        if (x & square(r,c)) std::cout << " (" << r << "," << c << ")";
    }
}

int main(int argc, char **argv) {
    bool literal=argc==2 && std::string(argv[1])=="--literal-corner";
    if (argc!=1 && !literal) throw std::invalid_argument("bad argument");
    Solver game(literal);
    Position opening=start(square(1,1));
    if (!game.losing(opening)) throw std::logic_error("corner refuted");
    std::cout << "Corner leaves P\n";
    for (Mask s=opening.b; s; s=(s-1)&opening.b) {
        Position y=opening.play(s);
        std::cout << "After"; coordinates(s);
        unsigned num=0;
        for (Mask t=y.b; t; t=(t-1)&y.b) {
            if (game.losing(y.play(t))) {
                ++num;
                std::cout << " reply"; coordinates(t);
                Mask expected=square(2,2);
                if (s==opening.b) expected|=square(1,3)|square(3,1);
                if (t!=expected) throw std::logic_error("unexpected reply");
            }
        }
        if (num!=1) throw std::logic_error("wrong number of replies");
        std::cout << std::endl;
    }
    if (!literal) {
        bool win[5][5]={};
        for (int r=1; r<=4; ++r) for (int c=r; c<=4; ++c)
            win[r][c]=game.losing(start(square(r,c)));
        int total=0;
        for (int r=1; r<=8; ++r) {
            for (int c=1; c<=8; ++c) {
                int i=std::min(r,9-r),j=std::min(c,9-c);
                bool ok=win[std::min(i,j)][std::max(i,j)];
                std::cout << (ok?'W':'.'); total+=ok;
            }
            std::cout << '\n';
        }
        std::cout << "winning squares=" << total << std::endl;
        if (total!=32) throw std::logic_error("wrong count");
    }
    game.stats();
}
