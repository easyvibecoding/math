#include <cmath>
#include <cstdio>
#include <random>
#include <vector>
using namespace std;
int C[486][5], cnt[81], sel[17], s[] = {1, 3, 9, 27};
vector<int> by[81];
int main() {
  // Enumerate all two-line crosses by center, then coordinate pair.
  mt19937 g(123);
  int n = 0;
  for (int x = 0; x < 81; x++)
    for (int i = 0; i < 4; i++)
      for (int j = 0; j < i; j++) {
        int k = 0;
        C[n][k++] = x;
        for (int a : {i, j})
          for (int b = 0; b < 3; b++)
            if (b != x / s[a] % 3)
              C[n][k++] = x + (b - x / s[a] % 3) * s[a];
        for (int v : C[n])
          by[v].push_back(n);
        n++;
      }
  // Replace a random cross by one covering an uncovered point.
  // Accept uphill moves with a decreasing temperature.
  int best = 81;
  for (int t = 0; t < 5000; t++) {
    int miss = 81;
    for (int &v : cnt)
      v = 0;
    for (int &a : sel) {
      a = g() % 486;
      for (int v : C[a])
        miss -= !cnt[v]++;
    }
    for (int it = 0; it < 50000; it++) {
      if (!miss)
        return 0;
      int p = g() % 81;
      while (cnt[p])
        p = g() % 81;
      int b = by[p][g() % 30], h = g() % 17, a = sel[h], delta = 0;
      for (int v : C[a])
        delta += !--cnt[v];
      for (int v : C[b])
        delta -= !cnt[v]++;
      if (delta <= 0 ||
          g() < 4294967296. * exp(-delta / (.52 - .42 * it / 50000.))) {
        sel[h] = b;
        miss += delta;
        if (miss < best) {
          best = miss;
          printf("%d: ", best);
          for (int i = 0; i < 17; i++)
            printf("%d%s", sel[i], i == 16 ? "" : " ");
          puts("");
          fflush(stdout);
          if (!best)
            return 0;
        }
      } else {
        for (int v : C[b])
          cnt[v]--;
        for (int v : C[a])
          cnt[v]++;
      }
    }
  }
}
