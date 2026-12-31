NAME mixed
OBJSENSE
 MAX
OBJNAME COST
ROWS
 N COST
 L budget
 G coverage
 E balance
COLUMNS
 M1 'MARKER' 'INTORG'
 units COST 1.25 budget 2
 units coverage 1 balance -1
 M2 'MARKER' 'INTEND'
 flow COST -3.0D-1 budget 1
 flow coverage .5 balance 1
 enable COST -2 coverage 4
RHS
 rhs COST -0.25 budget 10
 rhs coverage 2 balance -1
RANGES
 rng balance -3
BOUNDS
 UP bnd units 10
 FR bnd flow
 BV bnd enable
ENDATA
