"""Hero figure: Sprague-Grundy values of the small-divisor game for r = 2.

Standalone: recomputes g_2(n) by mex recursion and draws, on a log-scaled
heap axis, each value coloured by which term of min(v_2(n), floor(log_4 n)+1)
attains it, with the logarithmic cap drawn as a staircase.
"""

# Standard Library
from pathlib import Path

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402

HERE = Path(__file__).resolve().parent
N = 2**12
BLUE, ORANGE, INK, MUTED = '#257de0', '#f47230', '#222222', '#8a8a8a'


def grundy(n_max, r=2):
    g = [0] * (n_max + 1)
    for n in range(1, n_max + 1):
        opts = set()
        d = 1
        while d**r <= n:
            if n % d == 0:
                opts.add(g[n - d])
            d += 1
        m = 0
        while m in opts:
            m += 1
        g[n] = m
    return g


def v2(n):
    return (n & -n).bit_length() - 1


def cap(n):
    return (n.bit_length() - 1) // 2 + 1


def main():
    g = grundy(N)
    plt.rcParams.update({'font.size': 8, 'font.family': 'DejaVu Sans'})
    fig, ax = plt.subplots(figsize=(6.51, 1.60), dpi=300)
    xs_v = [n for n in range(4, N + 1) if v2(n) < cap(n)]
    xs_c = [n for n in range(4, N + 1) if v2(n) >= cap(n)]
    xs_s = list(range(1, 4))
    ax.scatter(xs_v, [g[n] for n in xs_v], s=3, color=BLUE, lw=0,
               label=r'$g_2(n)=v_2(n)$ (strictly below cap)', zorder=3)
    ax.scatter(xs_c, [g[n] for n in xs_c], s=9, color=ORANGE, lw=0,
               label=r'$g_2(n)=\lfloor\log_4 n\rfloor+1$ (cap binds or ties)',
               zorder=4)
    ax.scatter(xs_s, [g[n] for n in xs_s], s=9, color=INK, lw=0,
               label=r'$n<4$: $g_2(n)=n\ \mathrm{mod}\ 2$', zorder=4)
    stairs_x, stairs_y = [], []
    for k in range(0, 7):
        lo, hi = 4**k, min(4**(k + 1), N)
        stairs_x += [lo, hi]
        stairs_y += [k + 1, k + 1]
        if hi == N:
            break
    stairs_x += [N, N * 1.2]  # the cap steps up again at n = 4^6 = N
    stairs_y += [cap(N), cap(N)]
    ax.plot(stairs_x, stairs_y, color=MUTED, lw=1.0, ls='--', zorder=2,
            label=r'cap $\lfloor\log_4 n\rfloor+1$')
    ax.set_xscale('log', base=2)
    ax.set_xlim(0.8, N * 1.25)
    ax.set_ylim(-0.4, 7.4)
    ax.set_yticks(range(0, 8))
    ax.set_xticks([2**k for k in range(0, 13, 2)])
    ax.set_xticklabels([f'$2^{{{k}}}$' for k in range(0, 13, 2)])
    ax.set_xlabel(r'heap size $n$ (log scale)', labelpad=1)
    ax.set_ylabel(r'$g_2(n)$', labelpad=2)
    for side in ('top', 'right'):
        ax.spines[side].set_visible(False)
    ax.grid(axis='y', color='#e6e6e6', lw=0.5, zorder=0)
    legend = ax.legend(
        loc='upper left', frameon=True, facecolor='white', edgecolor='none',
        framealpha=1, fontsize=8, handletextpad=0.3, borderaxespad=0.1,
        borderpad=0.15, labelspacing=0.15, markerscale=1.6)
    fig.subplots_adjust(left=0.065, right=0.995, top=0.97, bottom=0.27)
    # The first cap step at height 3 starts at 16. Keep both the
    # staircase and its data points clear of the opaque legend.
    fig.canvas.draw()
    bounds = legend.get_window_extent(fig.canvas.get_renderer())
    margin = 2 * fig.dpi / 72
    x, y = ax.transData.inverted().transform(
        (bounds.x1 + margin, bounds.y0 - margin))
    if y <= cap(int(x)):
        raise ValueError(f'Legend overlaps the cap near n={x:g}, g={y:g}')
    print(f'Legend clearance with 2 pt margin: x<={x:.2f}, y>={y:.2f}')
    fig.savefig(HERE / 'hero.png', dpi=300)


if __name__ == '__main__':
    main()
