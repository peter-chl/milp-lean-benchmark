# Compact example | Exact optimum

The objective `cost` minimizes $1/4-3x/2+y/4$. The objective RHS is $-1/4$, which gives the positive offset. The BV bound requires integer $x$ with $0\le x\le 1$. The continuous variable $y$ has the default lower bound 0 and an upper bound of 4. The L row `link` has right side 0 and signed range $-2$, so its full meaning is

$$
-2\le 2x-y\le 0.
$$

The supplied values $x=1$ and $y=2$ satisfy both variable bounds and the integer domain. The row activity is 0, so both sides hold. The cost is $1/4-3/2+2/4=-3/4$.

For an arbitrary exact feasible assignment, the upper side of `link` gives $y\ge 2x$. The upper bound on $x$ then gives

$$
1/4-3x/2+y/4\ \ge\ 1/4-3x/2+2x/4\ =\ 1/4-x\ \ge\ -3/4.
$$

The supplied vector attains this lower bound. The absolute and relative gaps are both zero.

Lean checks membership of the exact column and row records and checks the objective offset and terms. It uses the generated objective theorem and proves the displayed inequality by linear arithmetic. The generated input checks independently compare the decoded model with the MPS and verify the original solution.
