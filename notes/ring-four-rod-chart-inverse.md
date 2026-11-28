# Recovering the balanced ring parameters

Let the finite axis be to the right of the horizon, with its vanishing direction parallel to the left exterior. Take the four-rod charge and finite Ernst equations (251)–(252) of Lucietti and Tomlinson (2020), the balance condition \(C=0\), and \(\lambda_D,\lambda_H,D>0\). Here \(D=2\lambda_H\lambda_D r_D^-\), and \(C\) is given by (37) of Lucietti and Tomlinson (2021) at \(n=0\). These assumptions determine a member of the signed balanced ring chart with exactly the given two lengths, angular velocities and momenta. The proof below includes the endpoint \(\omega_2=0\).

Write \(a=\lambda_D,\ H=\lambda_H,\ u=\omega_1,\ v=\omega_2,\ k=j_2,\ U=u^2,\ c=1-U\). Define
\[
s=D/a,\quad q=1-u j_1,\quad z=k^2/s,\quad \theta=q+Uz,\quad B=c-Ua .
\]
Thus \(s>0\), \(z\ge0\), \(k^2=sz\) and \(vk=q-H\). Equation (252) gives \(sf^D_0=kc\) and \(sf^D_1=-uak\). Substituting these into the definition of \(D\), the two equations (251), and \(C-D\) gives
\[
\begin{aligned}
as &= q^2-Uk^2-Bz,\\
U(a+H)&=c(1-\theta),\\
k(s+B+cq)&=vqs,\\
s&=1-q-\theta .
\end{aligned} \tag{1}
\]
For the last equality, subtraction at \(n=0\) gives \(C-D=a(2q-1)-ukf^D_1=a(2q-1+Uz)\). All substitutions through (1) use only the positive denominators \(a,D,s\).

If \(u=0\), then \(q=\theta=1\), and (1) gives \(s=-1\). Hence \(U>0\). Since \(a+H>0\), the second equation of (1) gives \(1-\theta\ne0\). Multiply the third equation by \(k/s\) to get
\[
z(s+B+cq)=q(q-H).
\]
Subtracting from the first equation in (1), using \(k^2=sz\), gives \(as=qH+cz(s+q)\). Multiply by \(U\), substitute \(Uz=\theta-q,\ s+q=1-\theta,\ UH=c(1-\theta)-Ua\), and simplify. The result is
\[
Ua(1-\theta)=c\theta(1-\theta).
\]
Cancellation and the second equation of (1) now give
\[
Ua=c\theta,\qquad U(2a+H)=c,\qquad UH=c(1-2\theta). \tag{2}
\]
In particular \(0<U<1\), and \(\theta=a/(2a+H)\) lies strictly between zero and \(1/2\).

To obtain \(j_1\), multiply the first equation of (1) by \(U\). Use \(U k^2=s(\theta-q)\), \(B=U(a+H)\), and \(s=1-q-\theta\). This gives
\[
(1+2a+H)q=a+(1+H)\theta-\theta^2 .
\]
Multiplying by \(U\) and substituting (2) gives \(q=(2-U)\theta(1-\theta)\). Equation (1) then gives
\[
s=(1-\theta)(1-(2-U)\theta).
\]
Also \(B=c(1-\theta)\) by (2), so \(s+B+cq=(2-U)(1-\theta)(1-U\theta)\). The third equation of (1) simplifies, after cancelling \((2-U)(1-\theta)>0\), to
\[
k(1-U\theta)=v\theta s. \tag{3}
\]

Define \(t=2-U+H/a\), as in (273), so \((t+U)\theta=1\) and \(t>2-U>1\). Equation (3) gives \(tk=vs\); thus \(k=0\) exactly when \(v=0\). The preceding expressions give
\[
\begin{aligned}
aU(t+U)&=1-U,& H&=a(t-2+U),\\
u j_1(t+U)^2&=1+(t-1+2U)(t-1+U),&
s(t+U)^2&=(t-1+U)(t-2+2U).
\end{aligned}
\]
Squaring \(tk=vs\) and using \(U k^2=s(\theta-q)\) gives \(U v^2s=t^2(\theta-q)\). Since \((\theta-q)(t+U)^2=U^2-(t-2)(1-U)\), this yields (268). The two positive factors in \(s(t+U)^2\) justify its denominator; the spin identities give the signed momenta in (267).

If \(v\ne0\), positivity on the left of \(Uv^2s=t^2(\theta-q)\) implies \(U^2-(t-2)c>0\). The identity \(U^2+2c=1+c^2\) gives \(t<c+1/c\). The lower bound \(c<t-1\) follows from \(H/a>0\). These are precisely (270) on the open two-spin family. If \(v=0\), then \(k=0,\theta=q\). Since \(\theta>0\), the formula for \(q\) gives \((2-U)\theta=c\). Equations (2) and \(u j_1=1-q\) give
\[
a=\frac{c^2}{U(2-U)},\qquad H=\frac{c}{2-U},\qquad j_1=\frac1{u(2-U)} ,
\]
which are (256)–(259). In both sectors \(u j_1=s+\theta>0\). In the open sector (3) gives \(v j_2=v^2\theta s/(1-U\theta)>0\), since \(0<U<1\) and \(0<\theta<1/2\). The parameter's Weyl side and primitive generator representative can therefore be set to the caller's marking. [Lean inverse and signed momenta](../lean/VacuumBlackHoles/RingFourRodChartInverse.lean)

At the \(n=0\) single-spin control \(u=1/2,\ v=0\), these expressions give \((H,a,j_1,k)=(3/7,9/7,8/7,0)\), \(\theta=3/7,\ s=1/7\), and \(t=25/12\). At the two-spin control \(u=2/3,\ v=17/12\), they give \((H,a,j_1,k)=(5/28,15/28,13/14,1/7)\), \(\theta=3/7,\ s=4/21\), and \(t=17/9\). Equations (1)–(3) also hold after either independent angular reversal, with the corresponding velocity and momentum changing sign. [Single-spin control](../lean/VacuumBlackHoles/Statement.lean) · [Two-spin control](../lean/VacuumBlackHoles/TwoSpinRingWitness.lean)

An independent review eliminated $q$ between the two reduced equations and recovered the factor $(1-θ)(Ua-(1-U)θ)$. It also checked the original equations by exact substitution for each angular sign at $u^2=1/9$, $t=2$, $v^2=9/5$.
