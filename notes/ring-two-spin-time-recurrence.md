# Recovering the time jumps of a one-sided chain

Working derivation for two nonzero spins. Keep the angular factors and endpoint notation of [the single-spin recurrence](ring-one-spin-terminal-jump.md), but allow \(j_2\) and \(\beta=f_0^L\) to be nonzero. Write \(g=f_1^L\), \(w_R=f_1^R\), \(\alpha=-f_0^R\), \(\gamma=\beta j_2\). Put
\[
 D(y)=y(y+1-h)+\gamma,\qquad W_0(y)=(y+\gamma)\omega-\beta(y-h)(0,1).
\]
Multiplication of the left exterior inverse, the horizon transfer and the axial suffix in the native time symmetry entries gives
\[
    D\pi+W_0K=(-j_1y+g j_2,-j_2).
\]
At each upper pole \(x_i\), admissibility ensures the next angular factor does not kill the preceding generator. Therefore \(D(x_i)f_i=W_{i-1}(x_i)c_i\) and the update
\[
    W_i=W_{i-1}+\frac{W_{i-1}c_i-D f_i}{y-x_i}v_i
\]
is an affine row. The terminal right block gives
\[
   W_k(y)=(\alpha (y+1+S)-j_1,j_2),\qquad
   \alpha D(Z)=j_1 Z+j_2(w_R-g).
\]
Inverting the last angular factor gives, for \(E=L\) and \(c_E=e(-z,1)^T\),
\[
 \boxed{\quad f_0^E=\frac{e}{D(Y)}[j_2-z(\alpha(Y+1+S)-j_1)] .\quad}
\]
In fact \(W_{k-1}=W_k+[D f_E-W_k c_E]v_E/(y-Y)\) is regular at \(Y\). The boxed formula depends on the preceding chain through just its exterior time and angular readings and the global momenta. At one spin it reduces to (3) of the preceding note. Exact controls and independent review are in progress.

Independent review reconstructed both skew entries, checked invertibility of the remaining factors and verified the right endpoint in all angular signs. At an ordinary right coordinate, the denominator is positive since \(D(h+s)=(h+s)(1+s)+\gamma>0\). The [native checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_one_spin_terminal_jump.py) tests the two-spin recurrence on all four spin-sign choices of the regular four-rod family and the general factorization before the last angular symmetry equation.
