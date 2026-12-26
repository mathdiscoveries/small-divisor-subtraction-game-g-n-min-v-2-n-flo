"""Hermetic exact computations for the small-divisor subtraction game.

Every computed number in the manuscript is produced here.  The script reads
no manuscript file (only the declared input trust-boundary.json for the
claim-share counts); it rebuilds the Sprague-Grundy values of the game
"remove a divisor d of n with d^r <= n" by exhaustive mex recursion and
asserts each statement the text makes about them.
"""

# Standard Library
import contextlib
import io
import json
from pathlib import Path

# First Party
from ouropen_emit import Emitter

HERE = Path(__file__).resolve().parent
LOG2_N = 18  # input_param: positions 0 <= n <= 2**LOG2_N are computed
R_MIN = 2  # input_param: smallest exponent of the theorem
R_MAX = 5  # input_param: largest exponent checked exhaustively
LEMMA_LOG2 = 14  # input_param: lemma checks run for n <= 2**LEMMA_LOG2
WIN_LOG2 = 12  # input_param: direct win/lose recursion for n <= 2**WIN_LOG2


# --- witness box (printed verbatim in Section 1) begin ---
def g(n, memo={0: 0}):  # Sprague-Grundy value, r = 2
    if n not in memo:
        opts = {g(n - d) for d in range(1, n + 1)
                if n % d == 0 and d * d <= n}
        memo[n] = min(set(range(len(opts) + 1)) - opts)
    return memo[n]
def v2(n): return (n & -n).bit_length() - 1
def cap(n): return (n.bit_length() - 1)//2 + 1
def witness_box():  # the box's last two lines, run as printed
    print(all(g(n) == min(v2(n), cap(n))
              for n in range(4, 2**8)))
# --- witness box end ---


def val2(n):
    """2-adic valuation of n >= 1."""
    return (n & -n).bit_length() - 1


def ilog(b, n):
    """floor(log_b n) for n >= 1 and b >= 2, by exact integer steps."""
    k, p = 0, b
    while p <= n:
        k, p = k + 1, p * b
    return k


def mex(vals):
    m = 0
    while m in vals:
        m += 1
    return m


def legal_divisors(r, n_max):
    """divs[n] lists every d >= 1 with d | n and d**r <= n."""
    divs = [[] for _ in range(n_max + 1)]
    d = 1
    while d**r <= n_max:
        for n in range(max(d, d**r), n_max + 1, d):
            if n % d == 0 and d**r <= n:
                divs[n].append(d)
        d += 1
    return divs


def grundy_table(r, n_max):
    divs = legal_divisors(r, n_max)
    g_r = [0] * (n_max + 1)
    for n in range(1, n_max + 1):
        g_r[n] = mex({g_r[n - d] for d in divs[n]})
    return g_r, divs


def formula(r, n):
    """The closed form of the main theorem for n >= 2**r."""
    return min(val2(n), ilog(2**r, n) + 1)


def check_tables(e, n_max):
    """Formula, parity law and P-positions for every r in the range."""
    tables = {}
    agree_total = 0
    for r in range(R_MIN, R_MAX + 1):
        g_r, divs = grundy_table(r, n_max)
        tables[r] = (g_r, divs)
        lo = 2**r
        big = sum(1 for n in range(lo, n_max + 1) if g_r[n] == formula(r, n))
        e.check(f'formula_r{r}', big == n_max + 1 - lo, f'{big} agree')
        small = all(g_r[n] == n % 2 for n in range(lo))
        e.check(f'parity_below_r{r}', small, f'n < 2^{r}')
        losing = [n for n in range(n_max + 1) if g_r[n] == 0]
        parity = [n for n in range(n_max + 1)
                  if (n < lo and n % 2 == 0) or (n >= lo and n % 2 == 1)]
        e.check(f'p_positions_r{r}', losing == parity, f'r={r}')
        e.check(f'value_at_2r_r{r}', g_r[lo] == 2, f'g({lo}) = 2')
        agree_total += big + lo
    span = R_MAX - R_MIN + 1
    e.emit('r_min', R_MIN, note='input_param: smallest exponent r')
    e.emit('r_max', R_MAX, note='input_param: largest exponent r checked')
    e.emit('r_count', span, note='number of exponents checked')
    e.emit('n_max', n_max, note='largest heap size checked')
    e.emit('log2_n_max', LOG2_N, note='input_param: n_max = 2^LOG2_N')
    e.emit('positions_total', agree_total,
           note='(r, n) pairs whose computed value matches Theorems 1 and 2')
    e.check('positions_total', agree_total == span * (n_max + 1),
            'every position in range checked')
    return tables


def check_r2_profile(e, g2, n_max):
    """Value profile for r = 2: first occurrence and the largest value."""
    first = {}
    for n in range(n_max + 1):
        first.setdefault(g2[n], n)
    top = max(g2)
    e.check('r2_first_occurrence',
            all(first[k] == 4**(k - 1) for k in range(2, top + 1)),
            'g_2 first reaches k >= 2 at n = 4^(k-1)')
    e.check('r2_small_values', g2[:4] == [0, 1, 0, 1], str(g2[:4]))
    e.emit('r2_max_value', top, note='largest g_2(n) for n <= n_max')
    e.emit('r2_max_value_at', first[top], note='first n with that value')
    e.check('r2_max_formula', top == LOG2_N // 2 + 1, f'top={top}')
    rows = []
    for k in range(top + 1):
        cnt = sum(1 for n in range(n_max + 1) if g2[n] == k)
        rows.append(f'{k} & {first[k]:,} & {cnt:,} \\\\'.replace(',', '{,}'))
        e.emit(f'r2_count_{k}', cnt, note=f'#n <= n_max with g_2(n) = {k}')
    e.emit_table('r2_profile', '\n'.join(rows))
    # exact parity split of the value-0 heaps in 0 <= n <= n_max
    zero_odd = sum(1 for n in range(1, n_max + 1, 2) if g2[n] == 0)
    e.check('r2_zero_even_heaps',
            [n for n in range(0, n_max + 1, 2) if g2[n] == 0] == [0, 2],
            'even heaps with g_2 = 0 are exactly 0 and 2')
    e.check('r2_nonzero_odd_heaps',
            [n for n in range(1, n_max + 1, 2) if g2[n] != 0] == [1, 3],
            'odd heaps with g_2 != 0 are exactly 1 and 3')
    e.emit('r2_heaps', n_max + 1, note='heaps 0 <= n <= n_max')
    e.emit('r2_zero_odd', zero_odd, note='odd n <= n_max with g_2(n) = 0')
    e.emit('r2_first_three', first[3], note='first n with g_2(n) = 3')
    # the r = 2 rule allows d <= sqrt(n) only; the largest legal d at n_max
    e.emit('r2_sqrt_cap', 2**(LOG2_N // 2), note='sqrt(n_max)')


def check_lemmas(e, tables):
    """Check the region, both valuation cases, size and reach in range."""
    moves = 0
    for r in range(R_MIN, R_MAX + 1):
        g_r, divs = tables[r]
        lo = 2**r
        for n in range(lo + 1, 2**LEMMA_LOG2 + 1):
            vn, ln = val2(n), ilog(lo, n)
            for d in divs[n]:
                moves += 1
                m = n - d
                if m < lo:
                    raise AssertionError(f'move leaves region: {r},{n},{d}')
                vd = val2(d)
                if vd < vn and val2(m) != vd:
                    raise AssertionError(f'valuation lemma: {n},{d}')
                if vd == vn and val2(m) < vn + 1:
                    raise AssertionError(f'valuation jump: {n},{d}')
                if vd == vn and m < lo**vn:
                    raise AssertionError(f'size lemma: {r},{n},{d}')
            for t in range(1, min(vn - 1, ln) + 1):
                if n - 2**t < lo**(t - 1):
                    raise AssertionError(f'reach lemma: {r},{n},{t}')
    e.check('lemmas_all_moves', moves > 0, f'{moves} legal moves')
    e.emit('lemma_moves', moves, note='legal moves checked against lemmas')
    e.emit('lemma_n_max', 2**LEMMA_LOG2, note='input_param: lemma checks n <= this')


def check_ruler(e, n_max):
    """Contrast r = 1: any divisor, n itself included, is legal."""
    g1 = [0] * (n_max + 1)
    divs = [[] for _ in range(n_max + 1)]
    for d in range(1, n_max + 1):
        for n in range(d, n_max + 1, d):
            divs[n].append(d)
    for n in range(1, n_max + 1):
        g1[n] = mex({g1[n - d] for d in divs[n]})
    ok = all(g1[n] == val2(n) + 1 for n in range(1, n_max + 1))
    e.check('ruler_r1', ok, 'g_1(n) = v_2(n) + 1')
    e.emit('r1_n_max', n_max, note='r = 1 contrast checked for n <= this')


def check_win_lose(e):
    """Direct normal-play recursion agrees with g_r(n) = 0."""
    n_win = 2**WIN_LOG2
    for r in range(R_MIN, R_MAX + 1):
        win = [False] * (n_win + 1)
        g_r, _ = grundy_table(r, n_win)
        for n in range(1, n_win + 1):
            d = 1
            while d**r <= n and not win[n]:
                win[n] = n % d == 0 and not win[n - d]
                d += 1
        e.check(f'win_lose_r{r}',
                all(win[n] == (g_r[n] != 0) for n in range(n_win + 1)),
                f'r={r}')
    e.emit('win_n_max', n_win, note='input_param: direct win/lose recursion n <= this')


def run_witness(e):
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        witness_box()
    e.check('witness_box_prints_true', out.getvalue() == 'True\n',
            out.getvalue())
    e.emit('witness_bound', 2**8,
           note='input_param: witness box checks 4 <= n < this bound')
    e.emit('witness_g16', g(16), note='g_2(16) from the witness function')


def claim_share(e):
    """Claim-share totals read from the trust ledger (an allowed input)."""
    tb = json.loads(HERE.joinpath('trust-boundary.json').read_text())
    claims = tb.get('claims', [])
    lean = [c for c in claims if c.get('tier') == 'lean_kernel']
    e.emit('main_claims', sum(1 for c in claims if c.get('in_main')))
    e.emit('main_lean', sum(1 for c in lean if c.get('in_main')))
    e.emit('all_claims', len(claims))
    e.emit('lean_claims', len(lean))
    e.emit('support_claims', sum(1 for c in claims if not c.get('in_main')))


def main():
    e = Emitter()
    claim_share(e)
    run_witness(e)
    n_max = 2**LOG2_N
    tables = check_tables(e, n_max)
    check_r2_profile(e, tables[2][0], n_max)
    check_lemmas(e, tables)
    check_ruler(e, n_max)
    check_win_lose(e)
    e.save()


if __name__ == '__main__':
    main()
