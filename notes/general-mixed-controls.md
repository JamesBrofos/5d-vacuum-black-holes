# Exact index-two and index-three tests with axes on both sides

Two static, endpoint-signed configurations test the [single-horizon index inequality](general-index-theorem.md). Every finite axis and the horizon have doubled length one. Both angular momenta, both angular velocities and all time Ernst jumps vanish. The exterior vectors are \(L=(0,1)\) and \(R=(1,0)\). In the table the entries are the finite vectors in physical order. Write \(P=D_+H_-R_-H_+\) for the horizon residue product in that inequality.

| Finite vectors and horizon | Squared index | Exact interval for \(P\) | Exact interval for \(\rho_R/\rho_L\) |
| --- | ---: | --- | --- |
| \((1,1),H,(-1,1),(0,1)\) | 4 | \((10,11)\) | \((50,51)\) |
| \((1,1),(1,2),H,(2,1),(1,1)\) | 9 | \((25,26)\) | \((138,139)\) |

Choose complement \((0,1)\) for each left finite axis and \((1,0)\) for each right finite axis. The spatial jumps in the six-rod example are \((x,t,u)\). In the reflection-symmetric seven-rod example they are \((x,t,t,x)\). These quantities are the upper values of the spatial Ernst potential in the lower-zero gauges. [Original equations (106), (119), (143)–(147)](../references/lucietti-tomlinson-2020/paper.pdf)

For the finite axis with complement \(c_i\), vector \(v_i\), doubled length \(\lambda_i\), spatial jump \(f_i\), and doubled upper node \(z_i\), form
\[
 T_i=\begin{pmatrix}c_i\\v_i\end{pmatrix}^{-1}
       \binom{-f_i}{\lambda_i}v_i,\qquad S=\sum_i T_i .
\]
Number the angular coordinates \(1,2\), put the first node at zero and write \(Z\) for the last node. The static spatial block of the forward transfer, after denominators have been cleared, is
\[
 W(y)=\begin{pmatrix}-y&S_{12}\\0&1\end{pmatrix}
       \prod_i\left((y-z_i)I+T_i\right)
       \begin{pmatrix}y-Z&0\\-S_{21}&-1\end{pmatrix}.
\]
The product is over finite axes in physical order. The static horizon transfer acts as the identity on this block. Original spectral symmetry is equivalent to vanishing of every coefficient of \(W_{12}+W_{21}\), since the angular part of the infinity matrix is \(\operatorname{diag}(1,-1)\).

For six rods, these coefficients define an irreducible degree-ten equation for \(u\) and two linear equations determining \(x,t\) over \(\mathbb Q(u)\). Choose the unique \(u\) in \((-216/1000,-215/1000)\). For seven rods they define an irreducible degree-nine equation for \(t\) and determine \(x=(5-18t^3-42t^2-3t)/(30t^2+58t+3)\). Choose the unique \(t\) in \((-481/1000,-480/1000)\).

The computation checks the original three-dimensional spectral skews and lower gauges by reduction in these number fields. Rational root isolation and interval evaluation prove all ten or twelve endpoint signs and both interval bounds in the table. Each example also satisfies the two exterior principal-minor inequalities and the exact global residue product. Changing each finite complement to \(\sigma c+s v\) and the vector to \(\delta v\), with \(\sigma,\delta\in\{-1,1\}\), sends its spatial jump to \(\delta(\sigma f-s\lambda)\). The computation repeats the original equations and endpoint readings after such frame changes with nonzero integral shears and both signs. Run `uv run python scripts/general_mixed_controls.py`. [Exact checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/general_mixed_controls.py)
