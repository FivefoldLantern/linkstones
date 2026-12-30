// Independent finite sanity check. Does NOT prove the result for arbitrary n.
// C++17, no libraries beyond the standard library. Run beside families.txt.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>

using Mask = std::uint64_t;
using Key = std::pair<Mask, Mask>;
struct PairHash {
    std::size_t operator()(const Key& k) const {
        return k.first * 0xbffc3880c931d8b7ULL + k.second * 0x2447f52a133728f5ULL;
    }
};

// Bits in a column go from top to bottom. Disallow crossing a horizontal edge
// by stepping vertically out of the first or last row.
Mask adjacent(Mask x) {
    constexpr Mask top = 0x1111111111111111ULL;
    return (x << 4) | (x >> 4) | ((x & ~top) >> 1) | ((x & ~(top << 3)) << 1);
}

// Whole-board minimax. No component splitting, normalization, port codes,
// row reflection, response table, or periodicity. The optional shortcut
// handles a currently playable cell with no unmarked neighbour.
class Direct {
    const bool shortcut;
    std::unordered_map<Key, bool, PairHash> memo;
public:
    explicit Direct(bool use_shortcut) : shortcut(use_shortcut) {}
    bool losing(Mask w, Mask b) {
        if (!b) return true;
        if (shortcut && (b & ~adjacent(w))) return false;
        auto it = memo.find({w,b});
        if (it != memo.end()) return it->second;
        bool loss = true;
        for (Mask m = b; m; m = (m-1) & b) {
            Mask newly_available = w & adjacent(m);
            if (losing(w ^ newly_available, (b ^ m) | newly_available)) {
                loss = false;
                break;
            }
        }
        memo.emplace(Key{w,b}, loss);
        return loss;
    }
};

int main() {
    Direct direct(true), literal(false);
    std::ifstream input("families.txt");
    if (!input) throw std::runtime_error("missing families.txt");
    int count = 0;
    for (std::string line; std::getline(input, line); ) {
        const auto sep = line.find('+');
        if (sep == std::string::npos) throw std::runtime_error("missing +");
        int h = std::stoi(line.substr(sep+1));
        if (h < 1 || h > 5) throw std::runtime_error("tail length");
        Mask w=0, b=0;
        int offset=0;
        for (char c : line.substr(0,sep) + std::string(4*h, 'W')) {
            if (c=='/') continue;
            if (offset >= 64) throw std::runtime_error("oversize");
            if (c=='W') w |= Mask(1) << offset;
            else if (c=='B') b |= Mask(1) << offset;
            else if (c!='-') throw std::runtime_error("unknown cell");
            ++offset;
        }
        if (!direct.losing(w,b)) throw std::runtime_error("refuted " + line);
        ++count;
    }
    if (count != 56) throw std::runtime_error("row count");
    std::cout << count << " shortest representatives are losing for the mover.\n";

    // Zero-based bit addresses for the five first moves, indexed by n mod 5.
    constexpr std::array<int,5> opening{4, 8, 13, 4, 0};
    int checked=0, unpruned=0;
    for (int n=1; n<=10; ++n) {
        Mask board = (Mask(1) << (4*n))-1;
        int winning=0;
        for (int i=0; i<4*n; ++i) {
            Mask first = Mask(1)<<i;
            Mask b = board & adjacent(first);
            Mask w = board ^ b ^ first;
            bool works = direct.losing(w,b);
            ++checked;
            if (n<=4) {
                if (literal.losing(w,b) != works) throw std::runtime_error("shortcut");
                ++unpruned;
            }
            if (works) ++winning;
            if (n>=3 && i==opening[n%5] && !works) throw std::runtime_error("bad opening");
        }
        if ((winning>0) != (n>=3)) throw std::runtime_error("wrong winner");
        std::cout << "4x" << n << " winning openings = " << winning << std::endl;
    }
    std::cout << "Checked " << checked << " openings, " << unpruned
              << " also without the isolated-cell shortcut.\n";
}
