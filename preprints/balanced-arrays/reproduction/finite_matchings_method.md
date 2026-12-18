# Finite range: exact matching convolutions (prototype)

Fix k. Label the k occurrences within each of the four columns. A nonzero row is either a single labeled occurrence or a pair from different columns; pairs form a matching of e edges in K_{k,k,k,k}. Assign the 4k−e distinct nonempty rows injectively to the n labeled positions. Divide by (k!)⁴ because those labelings are free, including when column sums repeat. This gives
    a_{n,k} = (1/(k!)⁴) sum_e m_e (n)_(4k−e)
as also observed in the public issue. Computational improvement: split the calculation into two exact integer polynomial convolutions following inclusion-exclusion.

Let b_l=[z^l](sum_j (k)!/((k−2j)!2^j j!) z^j)^4, counting disjoint matchings of forbidden pairs within a column. The remaining 4k−2l vertices can be matched freely in K_{4k−2l} when taking an inclusion-exclusion term. Thus
    m_e = sum_{l≤e} (−1)^l b_l (4k−2l)! / [(4k−2e)! 2^(e−l)(e−l)!].
Use convolution of ((−1)^l b_l (4k−2l)! 2^l)_l with ((2k)!/r!)_r, exactly dividing by the product of the common factors (4k−2e)! 2^e (2k)! at each output. The signed convolution is split into positive and negative inputs. 
For all n up to N, the second convolution, for each k, uses (m_{2k−i})_i with ((N−2k)!/r!)_r. At output d=n−2k multiply by n! and divide by (k!)⁴(N−2k)!; this is exactly the falling-factorial sum, including the zeros for occupied-row count above n.
 
fast_coefficients.py implements the formula with base-2^w integer packing (Kronecker substitution). A block width w is chosen above the maximum possible coefficient bit count, so multiplication cannot cause carry between blocks. All divisions check exact divisibility, and through n=240 it was run and cross-checked against the direct formula on every n≤40 and evenly spaced n up to 240. Degree and signs up to larger bounds can be tested separately by finite_phase_fast.py, which uses floating point only to propose ordered dyadic points, and verifies all signs with integer Horner arithmetic. It does not assume those points exactly equal the phase grid.

Plain Python integer packing and an in-memory coefficient table will eventually exhaust reasonable resources; the method is a prototype. For thousands of rows, stream coefficient batches to avoid quadratic storage of large BigInts, and compare actual CPU/memory against faster exact multiplication or a strong rational interval certificate. A run that has not completed does not cover new rows.
