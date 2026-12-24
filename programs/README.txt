Programs for "Non-degeneracy of Riemannian Kottler metrics with negative cosmological constant" (Arhan Canli, Quantavane).
Python 3. Only check_einstein.py needs numpy. Each takes about a second or less. The proofs do not depend on them.
The optional argument is a random seed. A program ends with "RESULT ALL CHECKS PASSED" and exit code 0, or with exit code 1.

series.py               power series with coefficients modulo 2^61-1; the dimension n, k^2, w^2 and the mass are random residues
check_reduction.py      Lemmas 4 and 5: the constraint equations (E1)-(E5) give (E6), the function u and the master equation, also for
                        static modes and for m = 0; the fields of the gauge vectors for l = 1
check_einstein.py       independent of the constraint equations: linearised Einstein equations from the full metric in Riemannian signature,
                        modulo 2^31-1; the fields of the master equation are solutions, and the solution space has dimension two
check_deformation.py    Section 4: the identities (en), (Cdef), (D); the sign of C at 60000 random points
check_second_proof.py   Section 5: Kodama's static equation, exact; the signs used in the second proof, in floating point
check_tensor.py         Section 6.2: the identity behind the bound (T1); zeros of static modes at and below the bound, in floating point
run_and_check.sh        used by the workflow

Names in brackets are the labels in paper/main.tex. In the PDF they are: (T1) = (3), (E1) to (E5) = (8) to (12), (me) = (14), (E6) = (15),
(en) = (16), (Cdef) = (17), (D) = (18), (te) = (20).

"Exact" means exact modulo a prime at random values. An identity that holds in this sense for random values is false only with
a probability of about degree/p. This is a check, not a proof. The floating point parts are samples.
