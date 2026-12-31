# A solution exactly at the requested tolerance

The sole N row is `Obj`. No direction or constant is supplied, so the objective is to minimize $x$. Both $x$ and $y$ occur between the integer markers. The default lower bounds and the two UP cards imply $0\le x\le10001$ and $0\le y\le1$. Row `balance` is the equality $x+y=10001$.

The supplied assignment $x=10001,y=0$ consists of integers, satisfies the two intervals, and has $10001+0=10001$. Its objective is $P=10001$. For any feasible assignment, `balance` gives $x=10001-y$. The upper bound $y\le1$ then gives $x\ge10001-1=10000$. This proves a global lower bound $D=10000$.

Both bounds are positive. The absolute gap is $|10001-10000|=1$ and the relative gap is $1/\min(10001,10000)=1/10000=0.01\%$. The non-strict tolerance is met. The generated statement and its proof certify this tolerance.
