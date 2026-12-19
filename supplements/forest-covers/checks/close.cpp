// Closure of the inductive bounds for Forest covers of triples and four-sets.
// Javi Lopez with OpenAI Codex (GPT-6). MIT. C++17.
#include <algorithm>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using std::string;
using std::vector;
using std::max;

void check(bool condition, const string& message) {
    if (!condition) throw std::runtime_error(message);
}

// A state is q + 4m. The two bits of q are the grants from outside,
// and those of m are pairs available to the packing.
constexpr int low = -10000;
constexpr int count[4] = {0, 1, 1, 2};
constexpr int globals[] = {0, 1, 2, 3, 5, 7, 10, 11, 15};
int grant(int s) { return s % 4; }
int allow(int s) { return s / 4; }
int state(int q, int m) { return q + 4*m; }
bool subset(int p, int q) { return (p & q) == p; }

struct Table {
    int val[16][16];
    Table() {
        for (auto& row : val) std::fill(row, row + 16, low);
    }
    // The global pairs are ya,yc, the root pairs yu,au.
    // Permit additional unused capacity and additional grants at unit cost.
    void complete() {
        for (int g : globals) {
            for (int r = 0; r < 16; ++r) {
                for (int j : {1, 2, 4, 8})
                    if (r & j) val[g][r] = max(val[g][r], val[g][r ^ j]);
            }
        }
        // Increasing order of grants was just used at the root. Process paid
        // upgrades now, in decreasing order so all supersets are available.
        for (int i = 8; i >= 0; --i) {
            int g = globals[i];
            for (int r = 15; r >= 0; --r) {
                for (int j : {1, 2}) {
                    if (!(g & j)) val[g][r] = max(val[g][r], val[g + j][r] - 1);
                    if (!(r & j)) val[g][r] = max(val[g][r], val[g][r + j] - 1);
                }
            }
        }
    }
    bool wins(bool close_root) const {
        for (int p = 0; p < 4; ++p)
            for (int q = 0; q < 4; ++q)
                if (val[state(p,p)][state(q, close_root ? 3 : q)] >= count[p] + count[q])
                    return true;
        return false;
    }
};

struct Bound {
    int has, end, degree;
    Table a;
    // Once this root is internal, allocate its two available pairs between
    // the local strategy and the bound, and charge its grants just once.
    int hidden[16][16] = {};
    void prepare() {
        for (int g : globals) for (int t = 0; t < 16; ++t) {
            int best = low;
            for (int q = 0; q < 4; ++q)
                if (subset(grant(t), q))
                    best = max(best, a.val[g][state(q, 3 - allow(t))] - count[q]);
            hidden[g][t] = best;
        }
    }
};
using List = vector<Bound>;

List read_list(std::istream& in, int n) {
    int length;
    check(bool(in >> length) && n == length, "list length");
    List ans(n);
    for (auto& b : ans) {
        check(bool(in >> b.has >> b.end >> b.degree), "missing flags");
        check(0 <= b.has && b.has <= 1 && 0 <= b.end && b.end <= b.has &&
              0 <= b.degree && b.degree <= 2, "invalid flags");
        for (int g : globals) for (int r = 0; r < 16; ++r) {
            int x;
            check(bool(in >> x) && -3 <= x && x <= 3, "bad numerical entry");
            b.a.val[g][r] = x;
        }
        b.prepare();
    }
    return ans;
}

bool weaker_exists(const List& list, const Table& a, int has, int end, int degree) {
    for (const auto& b : list) {
        if (b.has < has || b.end > end || b.degree != std::min(2, degree)) continue;
        bool weaker = true;
        for (int g : globals) {
            for (int r = 0; r < 16; ++r)
                if (b.a.val[g][r] > a.val[g][r]) { weaker = false; break; }
            if (!weaker) break;
        }
        if (weaker) return true;
    }
    return false;
}

struct Rule {
    int g, root, left, right, score;
};
using Rules = vector<Rule>;
using Library = std::map<string,Rules>;

Library read_rules(std::istream& in) {
    Library lib;
    string name;
    while (in >> name) {
        int n;
        check(!lib.count(name) && bool(in >> n) && 0 < n && n < 1000, "rule header");
        for (int i = 0; i < n; ++i) {
            int r, o, h;
            check(bool(in >> r >> o >> h) && 0 <= r && r < 256 && 0 <= o && o < 256 &&
                  -30 <= h && h <= 30, "invalid rule");
            auto coord = [&](int j) { return state((r >> j) & 3, (o >> j) & 3); };
            lib[name].push_back({coord(0), coord(2), coord(4), coord(6), h});
        }
    }
    std::set<string> expected{"V0", "V1", "V2", "V3", "E"};
    for (char k : string("PQCD")) for (char a : string("0123"))
        for (char b : string("0123")) expected.insert(string{k,a,b});
    for (char a : string("01")) {
        expected.insert(string{'U',a});
        for (char c : string("-rs")) expected.insert(string{'T',c,a});
        for (char b : string("01")) {
            expected.insert(string{'H',a,b});
            for (char d : string("01")) {
                expected.insert(string{'O',a,b,d});
                for (char c : string("-sw")) expected.insert(string{'N',c,a,b,d});
            }
        }
    }
    check(expected.size() == 113 && lib.size() == 113, "incomplete library");
    for (const auto& k : expected) check(lib.count(k), "missing piece " + k);
    return lib;
}

// Compose one concrete local rule with up to two already bounded branches.
// Only the two global grants are shared by both branches.
Table construct(const Rules& rules, const Bound* left = nullptr, const Bound* right = nullptr) {
    Table a;
    for (const auto& t : rules) {
        for (int g : globals) {
            if (!subset(t.g, g)) continue;
            const int p = grant(g), available = allow(g) - allow(t.g);
            for (int m = available;; m = (m - 1) & available) {
                int score = t.score;
                if (left) score += left->hidden[state(p,m)][t.left];
                if (right) score += right->hidden[state(p, available - m)][t.right];
                a.val[g][t.root] = max(a.val[g][t.root], score);
                if (m == 0) break;
            }
        }
    }
    a.complete();
    return a;
}

int split(const Table& a, const Table& b, int p, int m, int q, int n) {
    int best = low;
    for (int i = m;; i = (i - 1) & m) {
        for (int j = n;; j = (j - 1) & n) {
            best = max(best, a.val[state(p,i)][state(q,j)] +
                             b.val[state(p,m-i)][state(q,n-j)]);
            if (j == 0) break;
        }
        if (i == 0) break;
    }
    return best;
}

Table join(const Table& a, const Table& b) {
    Table out;
    for (int g : globals) for (int r = 0; r < 16; ++r)
        out.val[g][r] = split(a, b, grant(g), allow(g), grant(r), allow(r));
    out.complete();
    return out;
}

// Close the third point of a terminal piece. Its pairs are now internal.
bool finish(const Table& a, const Table& b) {
    for (int p = 0; p < 4; ++p)
        for (int q = 0; q < 4; ++q)
            if (split(a, b, p, p, q, 3) >= count[p] + count[q]) return true;
    return false;
}

void induction(const Library& lib, const List& A, const List& J, const List& L) {
    for (int i = 0; i < 4; ++i) {
        Table initial = construct(lib.at("V" + std::to_string(i)));
        check(weaker_exists(A, initial, 0, 0, count[i]), "initial A");
        if (i < 2) check(weaker_exists(L, initial, 0, 0, count[i]), "initial L");
    }
    int edges = 0;
    for (const auto& u : A) if (u.degree > 0) {
        Table arm = construct(lib.at("E"), &u);
        check(arm.wins(false) || weaker_exists(J, arm, u.has, 0, 1), "ordinary edge");
        ++edges;
    }
    int united[2] = {};
    for (int i = 0; i < 2; ++i) {
        const auto& base = i ? L : A;
        for (const auto& u : base) for (const auto& j : J) {
            if (u.end && j.end) continue;
            Table a = join(u.a, j.a);
            check(a.wins(false) || weaker_exists(base, a, u.has || j.has, u.end || j.end,
                                               u.degree + j.degree), "root union");
            ++united[i];
        }
    }
    int whole = 0;
    for (auto& u : A) if (u.has) {
        check(u.a.wins(true), "completion at an ordinary root");
        ++whole;
    }
    std::cout << "Ordinary arms " << edges << ", root unions " << united[0] << " and "
              << united[1] << ", whole branches " << whole << "\n";
}

void short_paths(const Library& lib, const List& A, const List& J, const List& L) {
    int counts[4] = {};
    for (int kind = 0; kind < 4; ++kind) {
        char k = "PQCD"[kind];
        bool centre = k == 'Q' || k == 'C';
        bool terminal = k == 'C' || k == 'D';
        const auto& first = terminal ? L : A;
        const auto& second = k == 'C' ? L : A;
        for (int missing = 0; missing < 4; ++missing) for (int arms = 0; arms < 4; ++arms) {
            string key = string(1,k) + std::to_string(missing) + std::to_string(arms);
            int du = 1 + (arms & 1), dv = (missing != 2) + count[arms];
            int dw = 1 + arms/2;
            if (centre) std::swap(du, dv);
            const auto& rules = lib.at(key);
            for (const auto& v : first) for (const auto& w : second) {
                if (w.end || (centre && v.end)) continue;
                if (v.degree + dv == 1 || w.degree + dw == 1) continue;
                Table a = construct(rules, &v, &w);
                check(a.wins(false) || (!terminal && weaker_exists(J, a, 1, !centre, du)), key);
                ++counts[kind];
            }
        }
    }
    std::cout << "Short paths P Q C D";
    for (int z : counts) std::cout << " " << z;
    std::cout << "\n";
}

void long_paths(const Library& lib, const List& A, const List& L) {
    for (char kind : string("TUHNO")) {
        int pieces = 0, pairs = 0, need_last = 0, triples = 0;
        for (const auto& [key, rules] : lib) if (key[0] == kind) {
            ++pieces;
            // Coordinates are the free endpoint v, then z or t, and finally
            // the third free point, if present.
            bool marked = kind == 'N' || kind == 'O';
            bool rz = key[kind == 'T' ? 2 : 1] == '1';
            bool tz = marked && key[key.size()-2] == '1';
            const auto& second = kind == 'T' && key[1] == 'r' ? L : A;
            const auto& third = kind == 'T' && key[1] == 's' ? L : A;
            for (const auto& v : A) if (!v.end && v.degree) for (const auto& z : second) {
                if (marked ? z.end || (!z.degree && !tz) : (!z.degree && !rz)) continue;
                ++pairs;
                Table a = construct(rules, &v, &z);
                if (a.wins(false)) continue;
                ++need_last;
                check(kind != 'U', key);
                for (const auto& w : third) {
                    if (kind == 'T' && (w.end || !w.degree)) continue;
                    if (kind == 'H' && !w.degree && key[2] == '0') continue;
                    check(finish(a, w.a), key);
                    ++triples;
                }
            }
        }
        std::cout << "Long paths " << kind << " pieces " << pieces << ", first pairs " << pairs
                  << ", requiring last " << need_last << ", last tests " << triples << "\n";
    }
}

void controls(const List& A) {
    Table bad;
    check(!weaker_exists(A, bad, 0, 0, 0), "unbounded loss accepted");
    Table a, b;
    a.val[5][0] = 2;
    b.val[5][0] = 1;
    check(split(a,b,1,1,0,0) < 0, "overlapping global occupations");
    a.val[0][4] = b.val[0][4] = 1;
    check(split(a,b,0,0,0,1) < 0, "overlapping root occupations");
    Table d;
    d.val[0][4] = 0;
    d.complete();
    check(!d.wins(false) && d.wins(true), "premature root closure");
    Table e;
    e.val[0][3] = 1;
    e.complete();
    check(e.val[0][0] == -1 && !e.wins(true), "upgrade without charge");
    Table f;
    f.val[7][0] = 1;
    f.complete();
    check(f.val[5][0] == 0 && !f.wins(false), "missing global charge");
    std::cout << "Six negative controls for table arithmetic\n";
}

int main(int argc, char** argv) {
    try {
        check(argc == 3, "expected tables.txt and strategies.txt");
        std::ifstream in(argv[1]), rules(argv[2]);
        check(in.good() && rules.good(), "missing input");
        auto A = read_list(in, 85);
        auto J = read_list(in, 59);
        auto L = read_list(in, 77);
        string tail;
        check(!(in >> tail), "trailing entries");
        auto lib = read_rules(rules);
        controls(A);
        induction(lib, A, J, L);
        short_paths(lib, A, J, L);
        long_paths(lib, A, L);
        std::cout << "Inductive closure verified\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr << "Verification failed at " << e.what() << "\n";
        return 1;
    }
}
