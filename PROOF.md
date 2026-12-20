# Cardozo's five-player obstruction: reconstruction

Source: Marcos Cardozo, [Subgame perfect equilibria in finite quitting games, arXiv:2612.27767v1](https://arxiv.org/html/2612.27767v1), Appendix C, Proposition 3. We reconstruct the instance with five players, $d=1/200$ and $\lambda=1$. This instance suffices for all eight FC #7960 questions. The family for larger player sets and other parameter values is outside this reconstruction.

## 1. Data and criterion

Index the players by $0,1,2,3,4$, and write $N=\{1,2,3,4\}$. The independent quit probabilities on a date are $h,p_1,p_2,p_3,p_4$. Write $T$ for the set of quitters from $N$. If there is never a quit, the payoff is $c=(1,-1,-1,-1,-1)$. Otherwise:
- Player 0 receives zero when quitting alone. If $T\ne\varnothing$, that player's prize is $1-10^6\mathbf1_{\{3,4\}\subseteq T}+(1/100)\mathbf1_{\{0\text{ quits}\}}$.
- If player 0 quits, a waiting player in $N$ receives the corresponding coordinate of $(2,1+\frac1{200}\mathbf1_{T=\varnothing},20,2)$. A quitting player in $N$ receives 1.
- If 0 waits and $T\ne\varnothing$, a waiting player $i\in N$ receives $\sum_{j\in T} A_{ij}$, where
$$
 A=\begin{pmatrix}0&4&2&-1\\1/4&0&-1&1/4\\-1&-1&0&4\\2&-1&4&0\end{pmatrix}.
$$
Player 2 receives that sum even if quitting, players 1 and 4 receive 0 if quitting, and player 3 receives $8\mathbf1_{4\in T}$ if quitting.

A behavioral profile is an arbitrary sequence of independent quit probabilities. At every live date the public history with unanimous waiting is the only possible live history, including histories of prescribed probability zero. Let $D$ be the supremum of the gain over honest expected terminal prize, over every date, player and unilateral behavioral response from that date. We show $D\ge\rho=10^{-14}$. Put $e=2\rho$, $k=10^6$, $\delta=1/100$, $\tau=1/200$, $\kappa=1/300$, and $\gamma=3\cdot10^{-5}$. In what follows all decimal constants are exact rationals.

## 2. Reduction from arbitrary calendars

Assume $D<\rho$. If joint perpetual survival has positive probability from a suffix, no future date has a certain quit in that suffix, the tail survival products tend to 1, and the chance of any exit from sufficiently late dates tends to zero. A core player's honest payoff tends to $-1$, while stopping immediately approaches 0. This is impossible.

Likewise, suppose the rivals of player $j$ have a positive chance of never quitting from a suffix. Their probability of any exit on late suffixes then tends to zero. Since honest play absorbs on every suffix, the expected honest prizes on late suffixes approach the solo-$j$ column (all prizes are bounded). For $j=0$, waiting forever gives player 0 a payoff tending to $1$. For $j=1,2,4$, respectively, player $3,4,1$ can quit immediately for a gain tending to at least $1$. For $j=3$, the gains from an immediate quit by players 2 and 0 are at least $1-p_3-o(1)$ and $1.01p_3-1-o(1)$; the larger is at least $1/201-o(1)$. Thus for every player the rivals absorb almost surely on every suffix.

Cut the calendar into successive finite blocks such that each player's rival survival product in a block is at most $1/2$. A joint survival product is then also at most $1/2$. At each cut record the vector of honest terminal payoffs and the vector of optimal-response suprema. These lie in a bounded finite-dimensional box. Two distinct cuts have records within any prescribed $\xi>0$. Repeat the entire intervening block. The honest payoff recursion over this block is affine with slope the joint survival product. The best-response recursion is a maximum of stopping scores and a passing score with slope the opposing survival product (equivalently, compose the one-date maps $z\mapsto\max\{Q,L+Oz\}$). Both are contractions with factor at most $1/2$. The fixed point is within $2\xi$ of the source terminal record, by the triangle inequality. The suffix maps inside the block are nonexpansive, so the error in regret at any phase is at most $4\xi$. These fixed points give actual terminal expectations and best-response suprema because every rival survival product vanishes on repetitions. Choosing $4\xi<\rho-D$ yields a periodic profile with worst-suffix regret below $\rho$. All subsequent estimates concern that profile, extended periodically to all integer dates. No bound on its period is imposed.

## 3. Local identities and summation estimates

For one date use $x_i$ for honest terminal expectation from the next date and $y_i$ from the current date. Use
$$
 m=1-\prod_{j\in N}(1-p_j),\quad
 O_i=\prod_{j\in N\setminus\{i\}}(1-p_j),\quad
 J=(1-h)(1-m),\quad \ell=h+\sum_{i\in N}p_i .
$$
Write $p_0=h$. Let $Q_i$ be the value of quitting now, $W_i$ the value of waiting now and then following the profile. The payoff rules yield, by expanding independent expectations,
$$
\begin{aligned}
 W_0&=(1-m)x_0+m-kp_3p_4,& Q_0-W_0&=\delta m-(1-m)x_0,\\
 W_1&=(1-h)(O_1x_1+4p_2+2p_3-p_4)+2h,&Q_1&=h,\\
 W_2&=(1-h)(O_2x_2+(p_1+p_4)/4-p_3)+h(1+\tau O_2),&
 Q_2&=h+(1-h)((p_1+p_4)/4-p_3),\\
 W_3&=(1-h)(O_3x_3-p_1-p_2+4p_4)+20h,&Q_3&=h+8(1-h)p_4,\\
 W_4&=(1-h)(O_4x_4+2p_1-p_2+4p_3)+2h,&Q_4&=h .
\end{aligned}
$$
In particular $W_2-Q_2=O_2((1-h)x_2+\tau h)$.
Put $E_i=p_i(Q_i-W_i)$, so $y_i=W_i+E_i$. The exact one-date tests give both $p_i(W_i-Q_i)\le\rho$ and $(1-p_i)(Q_i-W_i)\le\rho$, and each of $Q_i,W_i$ is at most $y_i+\rho$.

Let $\omega_t$ be the joint probability of reaching a date from the beginning of any chronological interval, $T_*$ the reach at its end. For an infinite suffix, $T_*=0$. Write $R_i=\sum_t\omega_t p_{it}$; this is at most 1, being the chance of participation in the first quit in the interval. Then
$$
                 \sum_t\omega_t[-E_i(t)]_+\le \rho\le e.                 \tag{A}
$$
To see this, let $V,V'$ be the current and next optimal-response suprema. Each is bounded and $V=\max(Q_i,W_i(V'))$. Subtracting the compliance recursion yields a sum of three nonnegative terms:
$$
 V-y_i=(1-p_i)(V-W_i(V'))+p_i(V-Q_i)+J(V'-x_i).
$$
The middle term bounds $[-E_i]_+$. Iterate this inequality, retaining the actual joint reaches. The proof applies to finite as well as infinite intervals. For any finite interval with entrance and terminal labels $Y,Z$, a recursion $y_i=Jx_i+F_i$ gives $Y_i=T_* Z_i+\sum \omega_t F_i$, by cancellation at inner cuts. A suffix is the limit of these identities with bounded endpoint labels.

## 4. A small core payoff, uniformly small $h$

### 4.1. A cut cannot have all four core payoffs at least $\gamma$

Suppose at some input all core coordinates are at least $\gamma/2$. If $1-m<\kappa$, the comparison for 0, using $x_0\le1.01$, gives $Q_0-W_0>\delta(1-\kappa)-1.01\kappa>1/200$. Consequently $1-h\le200e$. For players 1, 3, 4 the waiting premium is then greater than $1/2$, from their displayed formulas (the absolute values of these core prizes are at most 20). Their probabilities are at most $2e$ each. For 2 we have $W_2-Q_2\ge\tau h O_2$, so $p_2O_2\le e/(\tau h)$. Hence
$m=1-O_2+p_2O_2\le6e+e/[\tau(1-200e)]<1-\kappa$, impossible.

Now $O_2\ge1-m\ge\kappa$, and $W_2-Q_2\ge(1-h)\kappa\gamma/2$. This implies $(1-h)p_2\le4\cdot10^{-7}$. Use $O_i\ge1-\sum_{j\ne i}p_j$ in the waiting equations and replace $x_i$ by $\gamma/2$. For 4 the premium is at least $\gamma/2-2(1-h)p_2$; thus it exceeds $10^{-5}$, and $p_4\le2\cdot10^{-9}$. The analogous bound for 1 is $\gamma/2-2(1-h)p_4$, giving the same bound on $p_1$. For 3, whose premium contains $19h$, the possible loss compared with $\gamma/2$ is at most
$(1-h)[(\gamma/2)(p_1+p_2+p_4)+p_1+p_2+4p_4]<5.1\cdot10^{-7}$.
Thus $p_3\le2\cdot10^{-9}$ as well.

If a cut has every core coordinate at least $\gamma$, successively prepend dates while the half-threshold is satisfied. On every such interval, (A) and the premiums above bound the probability of any of 1, 3, 4 participating by $3\cdot10^5 e$, and the probability of an exit involving 2 without 0 by $2\cdot10^7e$. Together the probability of exiting without 0 is less than $5\cdot10^{-7}$. The actual core prizes are at least 1 if 0 participates and at least $-2$ otherwise. The entrance value of each core coordinate is therefore at least $\gamma-3(5\cdot10^{-7})>\gamma/2$, since on no exit one reaches the starting cut. Induction and periodicity extend the half-threshold to all dates. Apply the same bounds to infinite suffixes. Every core payoff is then at least $1-1.5\cdot10^{-6}$.

At these larger input prices the preceding premium inequalities can use $1-1.5\cdot10^{-6}$ in place of $\gamma/2$. Hence $W_1-Q_1,W_3-Q_3,W_4-Q_4>0.99$, and $W_2-Q_2\ge\tau O_2$. Now (A) implies that the probability of any core participation on a suffix is at most $3e/0.99+e/\tau$; also $p_4\le e/0.99$ at every date. An always-wait deviation by 0 faces certain rival absorption and gets at least $1-k(e/0.99)$, because conditional on a rival exit on a date the hazard of a 3–4 tie is $p_3p_4/m\le p_4$. Compliance gives at most $1.01(3e/0.99+e/\tau)$. Their difference exceeds $\rho$. We have proved
$$
                        \min_{i\in N}x_i<\gamma\quad\text{at every cut}. \tag{B}
$$

### 4.2. Preliminary bounds

The immediate quit scores give $y_1,y_3,y_4\ge h-e$ and $y_2\ge2h-1-e$. By (B), $h<3/4$. If $1-m<\kappa$ on any date, the first comparison in §4.1 again forces $1-h\le 200e$, impossible. Thus $1-m\ge\kappa$. The one-date upper comparisons imply
$$
\begin{gathered}
 Q_0-W_0\le4e,\qquad Q_i-W_i\le300e\ (i\in N),\\
 x_0\ge-1200e,\qquad x_1,x_3,x_4\ge-e,\qquad
 x_2\ge-\beta,\quad \beta=\tau H/(1-H)+360000e ,
 \qquad H=\max_t h_t.                                               \tag{C}
\end{gathered}
$$
Indeed the lower bounds on $x_0,x_2$ come from their waiting-premium formulas on the preceding date, using $1-m,O_2\ge\kappa$ and $1-h>1/4$. The other lower bounds follow from nonnegative quit scores. Also on every interval, $\sum\omega |E_i|\le301e$ for $i\in N$, since the positive part is at most $300ep_i$ and (A) controls the negative part.

### 4.3. A bound linking prices

From any cut look to the first date with $p_4\ge1/(3k)$, excluding that date, or use the whole suffix if there is no such date. At the terminal cut $Z_4\le H+3ke$ from the quit score and $p_4(W_4-Q_4)\le e$. Let $P$ be the chance of an exit involving a core member before that cut, $U$ the chance of 0 alone exiting. Under a deviation by 0 that waits to the cut and resumes, the opponent exit chance is at least $P$, and each such exit pays at least $2/3$ in conditional expectation because $kp_3p_4/m\le1/3$. The endpoint value is at least $-1200e$, so $x_0\ge (2/3)P-1201e$. Actual payoffs yield $x_2\ge U-P-\beta$ and $x_4\le6P+2U+H+3ke$. Eliminate $U,P$ to obtain
$$
                 x_4\le12x_0+2x_2+H+2\beta+10^{-7},                 \tag{D}
$$
where $12(1201e)+3ke<10^{-7}$.

### 4.4. Improve $H$ to $10^{-4}$

At a date attaining $h=H\ge10^{-4}$, $y_1,y_3,y_4>\gamma$, so $y_2<\gamma$. Put $v=h/(1-h)$, $u=v/m$, $z_i=p_i/m$ when $m>0$. From $Q_2\le y_2+e$ obtain $p_3\ge v/2+(p_1+p_4)/4$. This gives $m>0$, $p_4\le4p_3$, $m\le p_2+5p_3$. From $p_3(W_3-Q_3)\le e$ and (C),
$$
 19v\le p_1+p_2+4p_4+e+2e/h <p_1+p_2+4p_4+10^{-5}v .
$$
As $p_i\le m$ this yields $m>3v$, $u<1/3$, and
$18.999u<z_1+z_2+4z_4$.
The comparison $h(W_0-Q_0)\le e$ gives $(1-m)x_0\le\delta m+e/h$.
Since $y_0=Jx_0+(1+h\delta)m-kp_3p_4\ge-1200e$, we have
$kp_3p_4\le1.01m+e/h+1200e<1.02m$. Hence
$z_3z_4<0.0102u$, using $v\ge10^{-4}$. With $z_4\le4z_3$ this gives $z_4^2<0.0408u$ and $z_4<0.117$.

Because $m\le p_2+5p_3$, $4p_2+2p_3\ge0.4m$. The premium of 1 exceeds $(1-h)(0.4m-p_4)-e>0.07m$.
Thus $p_1\le15e/m<10^{-5}v$, $z_1<0.0001$. Inserting $z_4<0.117$ into the inequality for $u$ gives $u<0.078$. Squaring and inserting this into the bound on $z_4$ gives $z_4<0.057$; inserting that gives $u<0.065$.

In fact $p_2\ge v$. If $z_2\ge0.1$, this follows from $u<0.065$. Otherwise $\sum z_i\ge1$ gives $z_3>0.84$, so $z_4<0.013u$ by the product bound. Then $18.999u<10^{-5}u+z_2+0.052u$, even implying $z_2>18u$.

Use $p_2(W_2-Q_2)\le e$ and $O_2\ge\kappa$ to get
$$
 x_2\le-\tau v+4e/(\kappa h),\quad
 x_2+\beta\le4e/(\kappa h)+360000e<2.5\cdot10^{-7}.
$$
The second inequality uses $h=H$. Also $Q_2\ge y_2-e/p_2\ge-\beta-e/p_2$. For the fixed parameters $\beta=\tau v+360000e<1.006v$; $1/(1-h)=1+v<1.065$. Solving the last lower bound for $p_3$ gives
$$
 z_3\le u+(z_1+z_4)/4+(\beta+e/p_2)/((1-h)m)
 <2.08u+(z_1+z_4)/4+10^{-6}.
$$
If $z_3\ge0.12$, the product bound implies $z_4<0.0056$, then $u<0.054$; the last inequality gives $z_3<0.12$, impossible. Thus $z_2>0.822$. Now $Q_4-W_4\le300e$ implies
$$
 (1-m)x_4\ge (1-p_4)(p_2-4p_3-2p_1-v-1200e)>0.25m .
$$
For the strict bound divide by $m$, use $1-p_4>0.943$, $z_2-z_3\,4-2z_1-u>0.822-0.48-0.0002-0.065$, and $1200e/m<8\cdot10^{-8}$.
On the other hand multiplying (D) by $1-m$, using the bound on $(1-m)x_0$, and using $x_2+\beta<2.5\cdot10^{-7}$, yields
$$
 (1-m)x_4 <0.12m+12e/h+6\cdot10^{-7}+h<0.19m ,
$$
since $m>3v\ge3\cdot10^{-4}$ and $h\le v<0.065m$. Contradiction. Therefore
$$
                      H<10^{-4},\qquad \beta<0.000102.                \tag{E}
$$

## 5. Two coordinates cannot remain small and large in combination

Set $s=0.001$, $r=0.015$. We prove $x_3\le s\Rightarrow x_4<r$ at all cuts.

We first record an unweighted estimate. Partition a chronological interval with $\sum\ell\le7$ greedily into pieces of total at most $1/2$, with any date larger than $1/2$ a piece by itself. Two consecutive pieces have total greater than $1/2$, so there are at most 29 pieces. Inside each piece all joint reaches from its start are at least $1/2$ (a singleton has reach 1). Applying (A) on each piece and the upper bounds in (C) gives
$$
  \sum [-E_i]_+\le60e\ (0\le i\le4),\qquad
  \sum |E_i|\le3000e\ (i\in N).                                      \tag{F}
$$
The same estimates hold when the interval is listed backward.

Suppose an initial backward cut has $x_3\le s$, $x_4\ge r$. Prepend dates up to total activity at least 2, which is possible by periodicity and absorption. This interval has total at most 7 because one date has activity at most 5. Consider any prefix of the backward interval for which each input obeys $x_3\le2s,\ x_4\ge r/2$, including the final move. Write $P_j=\sum p_j$ without reaches, including $P_0=\sum h$. We show its output still satisfies the two bounds.

The bound on $Q_3-W_3$ in (C) gives
$p_1+p_2+4p_4\le 2s+(19h+300e)/(1-h)<0.004$.
The formulas in §3 give
$$
 W_4\ge\min(x_4,r)-(1+r)p_2,\quad
 W_1\ge\min(x_1,1)+h-3p_4.                                          \tag{G}
$$
These follow by using the union lower bound on each $O_i$ and the indicated clipped input, whose coefficients for the other positive terms are nonnegative. The fourth player's premium is greater than $r/2-1.015(0.004)-10^{-4}>0.003$. Thus $y_4>r/6$ and $P_4\le2\cdot10^4e$ by (F).

If $x_2\le r/8$, (D) implies
$12x_0\ge r/2-2(r/8)-H-2\beta-10^{-7}>0.00336$.
Since $y_2\ge-\beta$, its waiting equation gives
$$
 p_3\le r/8+(p_1+p_4)/4+((1+\tau)h+\beta+|E_2|)/(1-h)<0.0031 .
$$
Then $m<0.0071$ and $W_0-Q_0>(1-0.0071)0.00028-0.01(0.0071)>0.0002$. By (F),
$$
                  \sum_{x_2\le r/8}h\le3\cdot10^5 e.                 \tag{H}
$$
For any prefix ending with $y_1\le a\le0.00011$, (G) gives $\sum h\le a+e+3P_4+3000e$. Indeed if coordinate 1 ever reaches 1, it cannot subsequently fall to $a$, since the cumulative downward excess below the clipped value 1 is bounded by $3P_4+3000e$. Otherwise remove the clipping and telescope (G), starting at $x_1\ge-e$.

If $p_3\ge r/100$, then $y_3\le h+8p_4+100e/r<s$. If $p_3<r/100$ but $x_2>r/8$, using $O_2\ge1-p_1-p_3-p_4>0.995$ in the waiting formula gives $y_2>r/10$ (even dropping the positive $h$ term and the positive rival receipts). Since $y_4>r/6$, (B) implies $y_1<\gamma$ whenever $y_3>s$ in this latter case. Thus on dates with $y_3>s$, either (H) applies or $y_1<\gamma$. The cumulative $h$ on these dates is less than $3.1\cdot10^{-5}$, using the prefix-through-the-last-low-output bound for $a=\gamma$. Because $[y_3]_+\le[x_3]_++4p_4+20h+|E_3|$, telescope from the last cut at which the value is at most $s$, obtaining $y_3<s+20(3.1\cdot10^{-5})+4P_4+3000e<2s$.

For the full activity estimate, split at the last $y_1\le0.00011$ output, using an empty initial part if there is none. The first part has $h$-sum below $0.000111$. Throughout the remainder, $y_1-Q_1>10^{-5}$, so $\sum p_1\le6\cdot10^6e$ there by (F). Starting with its first input where $x_2\le r/16$, the coordinate stays below $r/8$ for all subsequent inputs. To verify this, as long as the latter bound holds, (H) controls $h$, and $[y_2]_+\le[x_2]_++(p_1+p_4)/4+2h+|E_2|$ controls the increase. Its cumulative bound is strictly below $r/16$. On the intervening part before this first input (or all of the remainder if none), the premium of 2 exceeds $(1-H)\kappa r/16>3\cdot10^{-6}$, and $\sum p_2\le2\cdot10^7e$. There use
$$
 y_3-x_3\ge(20-2s)h-(1+2s)(p_1+p_2)-2sp_4-|E_3|.
$$
This follows by expanding $W_3$ and using $x_3\le2s$. The starting and ending labels satisfy $x_3\ge-e$, $y_3<2s$, so telescoping shows the intervening $h$-sum is below $0.000101$. Combining the three portions gives $P_0<0.000213$.

On the whole string, expansion and $x_3\ge-e$ give
$y_3-x_3\le e\ell-(1-H)(p_1+p_2)+4p_4+20h+|E_3|$.
The starting third payoff is at most $s$ and the final one at least $-e$, hence $P_1+P_2<0.0053$, since the upper bound is
$(s+e+7e+80,000e+20(0.000213)+3000e)/(1-10^{-4})<0.0053$.
Iterating (G) with clipping at $r$ now yields
$y_4\ge r-1.015P_2-3000e>r/2$. This establishes the induction, including the output of the last move.
Over the full string, $\sum\ell\ge2$ implies $P_3>1.9$. The second-coordinate equation, $x_2\ge-\beta$, starting $x_2\le1+\tau$, and ending $y_2\ge-\beta$ imply
$$
 (1-H)P_3\le1+\tau+8\beta+(P_1+P_4)/4+2P_0+3000e<1.1 .
$$
Indeed the coefficient on $x_2$ reduces the negative part by at most $\beta\ell$. This is impossible. The proved implication is
$$
                         x_3\le s\ \Longrightarrow\ x_4<r.           \tag{I}
$$

## 6. Bounding participation of player 3

For players 1, 3 and 4 use $y_i=Jx_i+L_i+(1-h)O_i p_i x_i+E_i$, where $L_i$ is the part of $W_i$ without $x_i$. Player 2 has the same identity with its formula in §3. The negative contribution of the extra continuation term on each suffix is at most $e R_i$ for 1,3,4 and $\beta R_2$ for 2. For 2 we also have, by the positive waiting-premium bound and (A),
$$
                  \sum\omega p_2[x_2]_+\le e/((1-H)\kappa)<10^{-11}.  \tag{J}
$$
All intervals here have arbitrary length.

Take the weighted sum of rows $1,3,4$ with weights $1,3/4,4/3$. The corresponding coefficients of the singleton matrix are $23/12,23/12,22/3,2$. The coefficient of $h$ in the waiting formula is $2+15+8/3>23/12$. Therefore the flow term of this sum is at least $(23/12)(1-J)$. Negative extra continuation and error terms cost at most $2(1+3/4+4/3)e$ over an infinite suffix. It follows that
$$
                    x_1+\tfrac34x_3+\tfrac43x_4>1.91.               \tag{K}
$$

Mark any date with $y_3\le s$. At a mark, $y_4<r$ by (I) and $y_1>1.88$ by (K). Since $Q_1=h$, $p_1\le2e$ from $p_1(W_1-Q_1)\le e$. From $Q_3\le y_3+e$, $p_4<s$. If $p_2\ge s$, (J) applied at this single date gives $[x_2]_+\le10^{-11}/s$. The equation for 2, $y_2\ge-\beta$, and the upper bound on $h$ then give
$p_3\le10^{-11}/s+(p_1+p_4)/4+((1+\tau)H+\beta+301e)/(1-H)<0.3r$.
If $p_2<s$, row 4 gives $4(1-H)p_3\le r+s+302e$, also implying $p_3<0.3r$.

Let $B$ on an interval denote the contribution from unmarked dates to $R_3$. For such dates with $p_4<s/10$, $Q_3\le H+0.8s$ gives $y_3-Q_3>0.1s$, so their contribution is at most $10e/s$. On all dates, the expected losses from the tie of 3 and 4 obey $k\sum\omega p_3 p_4\le1.01+1200e$, because 0's total expected payoff on the suffix is at least $-1200e$ and the prizes before this loss are at most 1.01. The remaining unmarked dates thus contribute at most $10(1.01+1200e)/(ks)$. These two estimates give
$$
                              B<0.0102.                              \tag{L}
$$

Consider a chronological interval from one mark through another, on which all $y_1\ge0.01$. Its $R_3$ is at most $r+1.6B$, as follows. Remove the last date (whose conditional $p_3$ is below $0.3r$); the entrance and terminal payoff vectors $Y,Z$ now both have third coordinates at most $s$ and fourth coordinates below $r$. Keep the reaches from the original start throughout. $R_1\le200e$ on the shortened interval, by (A) since $y_1-Q_1>0.005$.

On its final part on which every input satisfies $x_2>s$, (J) gives $R_2\le10^{-11}/s$. Starting at the first mark of this part, if any, the telescoped fourth equation gives
$4(1-H)\sum\omega p_3\le r+10^{-11}/s+303e$ up to its end. The entrance label is weighted by its reach (at most 1), and the terminal label is at least $-e$. Before that first mark all dates are unmarked. Hence this final part contributes at most $0.26r+B$ to $R_3$. If it is the entire shortened interval we are done. Otherwise its starting second payoff is at most $s$, because the immediately preceding input was at most $s$. The telescoped second equation bounds $T_* Z_2\le s+0.26r+B+\beta+301e\le0.34r+B$. This also holds if that part is empty, as then $Z_2\le s$.

Now the following three bounds apply on the whole shortened interval:
$$
\begin{aligned}
 0.999R_3&\le0.35r+B+0.25R_4+1.01R_0,\\
 3.99R_4+20R_0&\le0.07r+R_2,\\
 0.999R_2&\le1.01r+1.01R_4+4R_3+2R_0 .
\end{aligned}                                                        \tag{M}
$$
For the first, telescope the second row, bound the terminal price by $0.34r+B$, the entrance from below by $-\beta$, the positive extra continuation by $10^{-11}$ from (J), $R_1\le200e$, and the positive error sum by $300e$. Use
$\beta+50e+10^{-11}+300e<0.01r$.
For the second, telescope the third row, whose positive terms are $4(1-h)p_4+20h$, and whose negative rival terms total at most $R_1+R_2$. Use $Y_3\le s$, the terminal and extra terms bounded below by $-e$ each, and (A). The slack $0.07r-s=0.00005$ covers $203e$.
For the third use
$y_4=Jx_4+(1-p_4)L_4+(1-p_4)E_4+p_4y_4$.
The latter participation term sums to at most $H R_4+e$ by (A) since $Q_4=h$; the negative term from player 2 is at most $-(1-H)R_2+R_4$ after multiplication by $1-p_4$. The positive terms are bounded by $2R_1+4R_3+2R_0$. With $T_*Z_4\le r$, $Y_4\ge-e$ and the upper bound on error sums, this gives
$(1-H)R_2\le r+(1+H)R_4+4R_3+2R_0+703e$.
Round using $703e<0.01r$.

Combine the last two inequalities of (M) to get
$2.97R_4+17.9R_0\le1.08r+4R_3$.
Multiplying by $0.085$ dominates the $R_4,R_0$ terms of the first inequality, so
$0.659R_3\le0.4418r+B$.
It follows that the shortened interval has $R_3\le0.7r+1.6B$. Restore the last date to give $R_3\le r+1.6B$. A single mark satisfies this bound directly.

On any finite chronological interval group consecutive marks into groups separated by dates with $y_1<0.01$. A mark has first payoff above 1.88, every terminal payoff of 1 is at most 6, and a separating low date has first payoff below 0.01. Therefore the reach $w$ of the low date from the first mark of the previous group satisfies $1.88<6(1-w)+0.01w$, giving $w<0.69$. The reaches of successive group starts sum to at most $1/(1-0.69)<3.25$. Apply the preceding marked-interval bound from each group start, multiply by its reach, and count unmarked dates outside groups at coefficient 1. By (L), the total participation of 3 is bounded by $3.25r+1.6(0.0102)<0.07$. Passing to a full suffix proves
$$
                               R_3<0.07                              \tag{N}
$$
(the numerical bound has strict slack).

## 7. Contradiction

For every nonempty quitting coalition $S$ let $a_j=\mathbf1_{j\in S}$. Its actual prizes obey
$$
             60r_2(S)-2r_3(S)-5r_4(S)+87a_3 \ge 7 .                 \tag{O}
$$
For coalitions with 0 this follows from $r_2\ge1,\ r_3\le20,\ r_4\le2$. If 0 and 3 are absent, the expression is
$7(a_1+a_2+a_4)+a_4(10a_1-5a_2)\ge7$ for every nonempty choice of $a_1,a_2,a_4$. If 3 is present without 0 and 4, it is $7+5a_1+5a_2$. With 3 and 4 but no 0 it is $26+15a_1$. This checks the entire table. The fixed value $\lambda=1$ allows us to omit the extra $\{0,2\}$ correction in the source.

Under compliance the first-exit distribution has mass 1. Average (O) using $x_3,x_4\ge-e$ and (N):
$x_2\ge(7-87(0.07)-7e)/60>0.015$ at every cut. Now (J) gives $R_2<0.001$ on every suffix.

An exit by 4 alone pays player 1 minus one and all other possible prizes to 1 are at most 6. Thus the probability of 4 alone is at most $(6+e)/7$. Telescope the fourth waiting equation, dropping the nonnegative terms and bounding the negative extra continuation and error terms by $2e$. It gives
$$
 x_4\ge2\Pr(\text{some of }0,1,3\text{ participates})-R_2-2e
 \ge 2(1-(6+e)/7-R_2)-R_2-2e>0.28 .
$$
In the first inequality use the union bound in the form $h+(1-h)(p_1+p_3)$ for the event at a date. The complement consists of 4 alone or an exit involving 2. The waiting premium is now bounded below by $y_4-Q_4>0.28-H$, so (A) gives $R_4<0.001$. An exit by 1 alone similarly has probability at most $(20+e)/21$, because it pays player 3 minus one and no prize of 3 exceeds 20. Telescope row 1 to obtain
$$
 x_1\ge2\Pr(\text{some of }0,3\text{ participates})-R_4-2e
 \ge 2(1-(20+e)/21-R_2-R_4)-R_4-2e>0.09 .
$$
Since $y_1-Q_1>0.09-H$, (A) gives $R_1<0.001$.

Consequently 0 quits alone with probability greater than $1-0.07-3(0.001)=0.927$ on every suffix. Every core player gets at least 1 on this event and at least $-2$ otherwise. Each core payoff exceeds $0.927-2(0.073)>1/2$, contrary to (B). This proves the desired bound for arbitrary behavioral calendars.

## 8. Transfer to all eight FC questions

Fix the FC #7960 declaration file and game API at bocowgill/formal-conjectures commit d860b206163d47532efabe7ad8caa4ec4ba69a9d. Use a finite game with five players and a live public state and one absorbing state for each nonempty quitter set. Players have two actions, Wait and Quit. From the live state, unanimous Wait stays there and any nonempty set of quitters goes to its permanent state, deterministically. The live reward equals $c$ for every action tuple; each permanent state pays its table vector for every tuple and remains there.

At every feasible live history, including those never reached under the profile, the continuation law for first exit is exactly that of an independent calendar from the history's date. Every arbitrary unilateral behavioral response along a live history is captured by a sequence of quit probabilities. After absorption no action affects payoff. Every feasible infinite trajectory has realized Cesàro average converging to either $c$ or its permanent vector, and all such averages are uniformly bounded. For each fixed history, player and profile (including unilateral deviations), dominated convergence makes the limiting expected average equal to the expected terminal payoff. Thus both expected-liminf evaluations and the limiting-mean evaluation equal that payoff. Uniform subgame regret implies terminal subgame regret by passing to the limit for each fixed deviation, with the history-specific threshold permitted.

For any tolerance below $10^{-14}$, the proved bound excludes a profile that satisfies even the continuation regret requirement alone. Therefore a state-indexed payoff target and uniform root witness cannot exist at that tolerance. The same counterexample excludes both long-run lower-limit refinements and the convergent-mean refinement; the finite-memory variants impose an additional witness condition and are also false. This transfer requires no common threshold across histories.

## Formal verification scope

The fixed five-player instance is formalized at tolerance $10^{-14}/2$. The concrete game is in [QuittingPayoffTable.lean](QuittingPayoffTable.lean); `Cardozo.no_path_profile` in [Solution.lean](Solution.lean) gives the contradiction for the actual FC behavioral strategy type. The eight declarations in that file close the four evaluation questions for both strategy classes. Cardozo is the author of the original counterexample. The formalized fixed tolerance suffices for all eight implications. The other parameter values and player counts in Proposition 3 and the sharper numerical bound remain outside the scope of the Lean development.


## Additional consequences for discounted evaluation and prescribed starts

### Uniform normalized discounting

Fix any profile, feasible history and player, and denote by $X_N$ the expected average of the next $N$ rewards. In this actual game $X_N→ L$, where $L$ is the expected terminal payoff. This applies to every unilateral behavioral deviation too. The exact Abel identity for the bounded process is

$$
D_\lambda = \sum_{n=0}^\infty (n+1)\lambda^2(1-\lambda)^n X_{n+1},\qquad 0<\lambda<1.
$$

The nonnegative weights sum to one, and the sum of the weights on every fixed finite prefix tends to zero as $\lambda\downarrow0$. Apply the identity to $X_{n+1}-L$. The sequence is bounded and its tail tends to zero. Hence for each $\delta>0$ there is a positive rate cutoff below which $|D_\lambda-L|\le\delta$. The Lean theorem `Cardozo.discounted_close` proves this estimate using the actual expected-discounted and expected-average definitions, the Abel identity in the bounded-payoff library, and its uniform bound on mixtures.

Suppose a fixed profile is uniformly discounted subgame-perfect at tolerance $\varepsilon$. Fix one feasible history, player and behavioral deviation. The corresponding incentive inequality holds for every positive rate below the history's cutoff. Both discounted payoffs converge at that history. Taking the limit gives the terminal incentive inequality with the very same $\varepsilon$. In Lean, `Cardozo.path_of_discountedAt` makes this passage by choosing a common sufficiently small rate for those two fixed profiles and the incentive comparison. This avoids exchanging a deviation supremum with a limit. Joint Cesàro–discounted subgame perfection includes the discounted condition with this same profile. Both conditions are ruled out by the fixed counterexample.

### Prescribed starts and strategy classes

In an ordinary quitting game, a history with a live current state must have started at the live state. Once a nonempty quitter set has occurred, the public state stays permanent. Thus a profile satisfying terminal incentives after all feasible histories rooted at the live state satisfies the global terminal incentive condition too. Every history outside that root has a permanent current state, where the terminal payoff is independent of subsequent play. The Lean lemmas `live_initial_of_live`, `payoff_permanent`, and `path_of_prescribed` implement this argument. They apply to profile-null histories as well.

The result `ordinary_quitting_counterexample` fixes the ordinary quitting-game transition structure, the perpetual reward vector $(1,-1,-1,-1,-1)$, a single live start, and one positive tolerance, then quantifies over all six evaluation criteria and unrestricted behavioral profiles. `all_start_criteria_false` and `prescribed_start_criteria_false` derive the payoff-existence versions. Their quantification over the witnessing profile class includes stationary strategies, clocked Markov strategies, clocked finite memory, periodic Markov strategies with a positive common period, and unrestricted profiles. In each case every unilateral behavioral deviation remains admissible. Root payoff approximation and subgame incentive cutoffs in the prescribed-start definitions can be combined by taking their maximum for horizons and minimum for normalized discount rates.

### Source boundaries

Moustakas asks in [*Topological recurrence and approximate equilibria in absorbing games*, §8.6, p. 35](https://hexagonmath.org/pdf/2612.02549v1#page=35) whether, after fixing a perpetual vector, every finite exit game has a periodic subgame-perfect approximate equilibrium. Cardozo identifies the negative answer in his [introduction and Proposition 3](https://arxiv.org/html/2612.27767v1#A3). An ordinary quitting game is an exit game with one quit action per player and certain absorption after any quit. The theorem `ordinary_quitting_counterexample` certifies this class and the perpetual vector, with failure against all independent behavioral profiles at a fixed tolerance. The periodic Markov corollary consequently applies. The related question in [Otte, *Periodic approximate equilibria in n-player quitting games*, p. 34](https://hexagonmath.org/pdf/2612.02039v1#page=34) is in the restricted setting of Ashkenazi-Golan et al. (2026), where every player strictly prefers quitting alone to perpetual continuation. Cardozo's Theorem 1(ii) answers that restricted question affirmatively. The formal counterexample concerns unrestricted payoffs.

The source for the additional evaluation/start/memory combinations is [we-solve Econ-1(b), (d)](https://we-solve.github.io/problems/equilibrium-payoffs-in-finite-multiplayer-stochastic-games/). The eight original FC #7960 statements are retained exactly. The additional declarations concern subgame perfection under uniform discounting, joint evaluations, and prescribed starts and restricted profile classes. Their quantifiers preserve a single profile across every sufficiently long horizon or sufficiently small positive rate at each tolerance. Unrestricted ordinary Nash payoff existence and the separate finite-deviation selection problem Econ-1(e) lie outside this proof.


### Individually named all-start refutations

The Comparator includes the 24 explicit combinations of the six evaluation criteria with unrestricted, finite-memory, stationary and Markov witnesses. The first five evaluation criteria supply 20 variants asked in Econ-1(a)–(d), including the eight original FC #7960 declarations. Uniform normalized discounting by itself supplies four corollaries. The 24 statements use a single counterexample. The general all-start and prescribed-start results and the periodic Markov result are selected separately as supporting declarations, without counting them as additional questions in this table.


## Four further consequences

### Terminal quitting-game subgame perfection (Econ-10(d))

The stopping-time formulation in [we-solve Econ-10(d)](https://we-solve.github.io/problems/ordinary-uniform-approximate-equilibria-in-quitting-games/) uses independent quitting probabilities after each survival history. Write $p_{t,i}(a_i)$ for the mixed action probabilities at date $t$, where $a_i$ is either wait or quit. For a fixed survival history of length $n$, let
$$
 w_t(a)=\prod_i p_{t,i}(a_i),\qquad
 R_{n,k}=\prod_{j<k} w_{n+j}(0).
$$
Here $0$ denotes unanimous waiting. The probability of first exit with a nonempty quitter set $a$ is
$$
 m_n(a)=\sum_{k\ge0} R_{n,k}w_{n+k}(a).
$$
The expected stopping-time payoff is
$$
 U_i(n)=\sum_{a\ne0}m_n(a)r_i(a)
       +\left(1-\sum_{a\ne0}m_n(a)\right)r_i(0).
$$
These definitions are formalized in [TerminalQuittingGames.lean](TerminalQuittingGames.lean). The finite first-exit masses increase and their sum is $1-R_{n,k}$ at truncation $k$. The finite terminal reward is the permanent prize at first exit, or the perpetual prize if the truncation survives. Its limit is $U_i(n)$. The proof connects it to the actual FC trajectory law and its expected pathwise limit. Any behavioral quitting calendar is implementable by using its date-$n$ prescriptions at the feasible all-wait history of length $n$. Any deviation at such a history induces a unilateral calendar replacement. Every live history has this form, and after absorption all actions have the same payoff. Consequently a terminal $\varepsilon$-SPE would satisfy the already excluded FC pathwise-liminf subgame incentives at $\varepsilon=10^{-14}/2$. The theorem `terminal_quitting_spe_false` refutes the universal existence question for arbitrary finite numbers of at least two players using the five-player witness.

### Ordinary stationary Nash equilibrium

Suppose an independently randomized stationary profile meets the ordinary terminal regret bound from the live state. At every surviving date $n$, the rivals use the same mixed actions as at date zero. Transplant any behavioral continuation deviation starting at date $n$ to the root, using at date $k$ the prescribed action distribution at the live history of length $n+k$. The shifted sequence of independent action laws is identical. All finite terminal truncations, and hence their limits, agree between the transplanted root deviation and the original continuation. The honest stationary terminal payoff is also independent of the survival date. The root inequality therefore gives the terminal inequality at every feasible live history. Permanent histories automatically satisfy it. This contradicts the fixed-tolerance obstruction. Each of the six ordinary criteria implies the root terminal inequality by the convergence already proved, including uniform discounting and joint uniformity. [StationaryNashCounterexample.lean](StationaryNashCounterexample.lean) formalizes this argument with unrestricted deviations. The result restricts the equilibrium witnesses to stationary profiles and does not assert priority over earlier stationary nonexistence examples.

### Signed recursive games

Replace every payoff to player $i$ by $r'_i(s)=r_i(s)-r_i(0)$. The live reward is identically zero. The state transition law, feasible histories, behavioral profiles and admissible deviations are unchanged under the explicit history conversion in [SignedRecursiveCounterexample.lean](SignedRecursiveCounterexample.lean). For each positive horizon the corresponding expected average is shifted by $-r_i(0)$, and the same equality holds for any positive normalized discount rate below one because the discounted weights sum to one. The pathwise limits and their expectations shift by the same constant. Thus every gain from deviation is preserved. The translated example refutes all six subgame-perfect criteria, including from a prescribed live start. For example, player 0 receives $0-1=-1$ on a sole exit by player 0, so the example has a negative absorbing reward.

### Deterministic games with exactly one unit prize per stage

Normalize the original rewards using
$$
 \widehat r_i(s)=\frac{r_i(s)+10^6}{10^7}.
$$
The rational table satisfies $|r_i(s)|\le10^6$ and $200r_i(s)$ is integral. Put $D=2\cdot10^9$. Then
$$
 c_i(s)=D\widehat r_i(s)=200(r_i(s)+10^6)
$$
is a nonnegative integer at most $4\cdot10^8$. With the five original players, $\sum_i c_i(s)\le D$. Add a passive sixth player with one action and give it $D-\sum_i c_i(s)$ prize slots. This defines a deterministic schedule of $D$ unit prizes for each source state.

At a block boundary the five original players simultaneously choose their source actions. The residual claimant has its forced action. Each of the following $D-1$ stages has forced actions for all players. The public state records the source state, realized source action vector and the slot. At the end of the block the deterministic source successor becomes the next block boundary. This decision-first schedule uses the same complete-block rewards as choosing the source action at the last slot. The state reward in the source depends only on the source state. The formalization uses public decision-first blocks and their actual recorded histories.

Every feasible source history embeds by inserting the forced prize slots. Decoding removes the slots and recovers the source history exactly, so this embedding is injective. An arbitrary prize-game behavioral profile $\pi$ projects to a source profile $\sigma$ by reading the players' mixed actions at the embedded decision histories. For every source deviation $\tau_i$ there is a prize-game deviation which equals $\tau_i$ at all embedded decision histories and can be defined arbitrarily elsewhere. Projection commutes with the unilateral revision. The action law at a decision boundary is the product of the source mixed actions and the dummy's point mass. The subsequent padding laws are point masses. Thus the law of each source turn, from any feasible source history including a profile-null history, maps to the actual marginal law at each phase of the corresponding block. Summing those marginal identities and the exact integer entitlements gives, for every $N\ge1$,
$$
 \gamma_i^{ND}(E(h),\pi)=\frac{\gamma_i^N(h,\sigma)+10^6}{10^7}.
$$
The same identity holds after every lifted deviation. This is checked in [DeterministicGame/BlockPayoffs.lean](DeterministicGame/BlockPayoffs.lean) and [UnitPrizeCounterexample.lean](UnitPrizeCounterexample.lean), extending the complete-block construction in the related [deterministic-game reduction](https://github.com/bocowgill/deterministic-game-reduction/tree/e9a0f5e69cf0c16140c53b5ef0776ae6935b7f11) to arbitrary encoded start histories.

The realized prize path almost surely follows coherent source turns at block starts, with forced phases in each block. The source state is eventually constant, whether play remains live forever or absorbs. The block reward totals depend only on the source state and are eventually constant as well. Hence complete-block trajectory averages converge, and the incomplete final block contributes a vanishing error because rewards are bounded and $D$ is fixed. Bounded convergence gives equality of the limiting expected average and the expected pathwise limit. The affine complete-block relation identifies that limit with the normalized source terminal value. Abel summation gives the same limit for normalized discounted payoffs as the rate tends to zero. These steps are checked in [UnitPrizePathLimits.lean](UnitPrizePathLimits.lean) and [BlockAverageLimits.lean](BlockAverageLimits.lean).

For any of the six evaluations, take a purported subgame-perfect profile at tolerance $\eta=10^{-14}/(2\cdot10^7)=1/(2\cdot10^{21})$. For each fixed source history and lifted deviation, the limit comparison under subgame perfection on the enlarged game gives a terminal gain at most $\eta$. Undoing the positive affine scale gives a source gain at most $10^7\eta=10^{-14}/2$. Complete-block comparisons are available at all sufficiently large multiples of $D$ whenever the criterion is uniform in horizons, and the rate threshold precedes all sufficiently small positive rates whenever the criterion is uniform in discounting. Every source history maps to a tested feasible prize-game history. The resulting source profile contradicts `no_path_profile`. The same enlarged six-player finite game thus refutes every evaluation. The declarations `unit_prize_uniform_false` and `unit_prize_all_criteria_false` use the actual finite-game payoff existence statements, including all behavioral profiles. The latter also covers every restricted profile class.


## Five qualitative consequences

### Change of the perpetual vector

The source of this extension is Cardozo's [Supplement, Proposition S2, equation (S4), and Proposition S3](https://arxiv.org/html/2612.27767v1#A4.S4). For the fixed five-player terminal table at $d=1/200$ and $\lambda=1$, Cardozo characterizes failure when player 0's perpetual payoff is positive and some rival's perpetual payoff is negative. We check the specific modified perpetual vector directly in Lean, using the previously proved fixed-tolerance obstruction. Set
$$
 c'=(101/100,-1,-1,-2,-1).
$$
The nonempty quitting coalitions have their original prizes. Player 0's perpetual payoff has increased, player 3's has decreased, and the other three are unchanged.

Assume that a calendar is terminal subgame-perfect at the original formalized tolerance $\rho=1/(2\cdot 10^{14})$ under $c'$. If the honest survival probability on some suffix had a positive limit, all sufficiently late suffixes would have finite-horizon survival at least $0.99$. Since player 1's perpetual payoff is still $-1$ and its maximum receipt is $6$, its honest expected payoff at such a suffix is at most $-0.93$. Its immediate quit payoff is nonnegative. This violates the required regret bound. Honest absorption therefore occurs almost surely on every suffix.

For player 3, consider its opponents' survival when it waits forever. If a suffix had positive limiting opposing survival, sufficiently late suffixes would have opposing survival at least $1-\delta$ on every finite horizon, where $\delta=10^{-12}$. Honest absorption on those suffixes then gives the solo-3 first-exit event probability at least $1-\delta$. Indeed, the probability that 3 quits in a finite window while its opponents never quit in that window is the opposing survival probability minus the honest survival probability. The actual honest receipt vector is within $2\cdot10^6\delta$ of the solo-3 vector. In particular, the second player (index 2) is paid at most $-1+2\cdot10^6\delta$, and player 0 is paid at most $1+2\cdot10^6\delta$. If $x_j$ is the probability of player $j$ quitting immediately at that suffix, then $x_4\le\delta$ and the immediate quit payoff of index 2 is at least $-x_3$. Its incentive bound forces $x_3\ge 1-2\cdot10^6\delta-\rho$. Player 0's immediate quit payoff is at least
$$
 1.01x_3-10^6 x_3x_4.
$$
This exceeds its honest payoff plus $\rho$, a contradiction. Thus the opponents of player 3 absorb almost surely when 3 waits forever, on every suffix. Any unilateral deviation by player 3 can only reduce survival relative to that always-wait deviation, so its perpetual reward is irrelevant to its evaluated deviations.

Honest payoffs consequently agree with those of the original table and original perpetual vector. For player 0, every deviation's payoff weakly increases with its perpetual payoff, so an incentive bound under the modified payoff implies the original bound. For player 3, the two deviation payoffs are equal by opposing absorption, and the other three players have exactly the original payoffs. The hypothetical profile would therefore be terminal subgame-perfect at $\rho$ for the original table, already excluded by `no_path_profile`. This direct argument, including the finite-window and limiting survival calculations, is proved in [PerpetualPayoffShift.lean](PerpetualPayoffShift.lean).

### Rational normalization and the public winner-set lottery

For each player $i$ let $\ell_i,u_i$ denote the minimum and maximum of its prizes over nonempty quitter sets. The finite table bounds and exact nonempty witnesses attaining them are checked in [PrizeNormalization.lean](PrizeNormalization.lean). They are
$$
 \ell=(-999999,-1,-1,-2,-1),\qquad
 u=(101/100,6,201/200,20,6).
$$
Every range $u_i-\ell_i$ is strictly positive and at most $1000001$. Put
$$
 p_i(a)=\frac{r'_i(a)-\ell_i}{u_i-\ell_i},
$$
where $r'$ is the modified table, including $c'$ at unanimous wait. All entries of $p$ are rational in $[0,1]$, and $p(0)=(1,0,0,0,0)$. Expectations of the original and the normalized terminal prizes obey the same affine identity, including the residual perpetual probability. A normalized deviation gain at most $\varepsilon_*=\rho/1000001$ yields an original gain at most $\rho$ for every player. Hence even this smaller common tolerance is excluded.

Construct a stochastic game with five players, a live state denoted $L$, and one permanent state $W$ for each subset of winners, including the empty set. At $L$ each player independently plays wait or quit. All wait returns deterministically to $L$. For every nonempty quit action vector $a$, the transition distribution is the product Bernoulli law whose probability of permanent winner set $W$ is
$$
 \prod_{i\in W} p_i(a)\prod_{i\notin W}(1-p_i(a)).
$$
Each permanent state has only singleton actions and returns deterministically to itself. Player 0's reward at $L$ is one and the others' rewards are zero. At $W$ the reward of $i$ is the indicator $\mathbf{1}_{\{i\in W\}}$. The weight sum and exact marginal winner probabilities are checked in [WinnerSetLottery.lean](WinnerSetLottery.lean).

Every feasible history ending at $L$ is the public record of unanimous waits of its given length. Reading an arbitrary lottery-game strategy profile at these records gives a quitting calendar. Conversely every unilateral calendar replacement is implementable as a history-dependent deviation in the actual game. These statements include histories with zero probability under the proposed profile. For any horizon $k$ and such history, the expected reward at continuation date $k$ is the sum of the finite first-exit masses times $p_i(a)$, plus the residual survival probability times $p_i(0)$. The proof obtains this identity from the actual finite-horizon expected-total recursion, using the difference of consecutive totals and the exact marginal winner probabilities.

Every trajectory almost surely eventually stays at one state, whether it forever waits at $L$ or reaches a permanent state. Expected averages, expected pathwise lower limits, and the limit of expected stage rewards therefore agree by bounded convergence. This limit is exactly the normalized stopping-time payoff. The normalized discounted limit agrees by Abel summation. These equalities apply to each fixed history, profile and unrestricted unilateral deviation, so uniform horizon and discount-rate incentive inequalities imply the terminal inequalities at the original fixed tolerance. The binary stage-reward game excludes all six evaluations even from the prescribed initial state $L$.

### Qualitative objectives with the actual history prefix

Define the good state set of player 0 to be $L$ together with permanent winner sets containing 0. For each other player its good set consists of permanent winner sets containing that player. Büchi means visits to the good set infinitely often. Co-Büchi means membership in the good set at all sufficiently late dates. Parity with priorities zero on the good set and one elsewhere uses the least recurring priority convention. Since a trajectory eventually stays at one state, all three satisfaction events coincide almost surely with membership of that final state in the good set.

For the mixed objective, player 0 uses safety with its good set and the other four players use reachability with theirs. The objective event includes the already observed state prefix, together with the future state sequence. At every feasible history rooted at $L$ and ending at $L$, the recorded prefix consists only of $L$. Thereafter any earlier state on the realized path is either $L$ or the final permanent state, because permanent states cannot be left. For player 0 the path satisfies safety exactly when its final state belongs to its good set. For the other four, $L$ is outside their good sets, so reachability holds exactly when the final state is winning for that player. Thus these events too have probability equal to the expected terminal payoff. At already permanent continuations there is no possibility of changing any objective payoff by a unilateral action.

[QualitativeQuestions.lean](QualitativeQuestions.lean) defines these exact events, including the least recurring even priority and the prefix-sensitive safety and reachability tests. It proves their measurability and that the expected indicator is the event probability. [QualitativeBridge.lean](QualitativeBridge.lean) identifies the indicator pathwise limit and transfers each of the six continuation criteria. [QualitativeCounterexamples.lean](QualitativeCounterexamples.lean) proves the four qualitative value identities at all feasible live subgames and excludes subgame-perfect profiles at $\varepsilon_*$ by the normalized terminal obstruction. In particular, the five selected declarations assert failure even at a prescribed live start. The proof also establishes the all-start versions. Qualitative objectives use ordinary satisfaction-probability comparisons, with all feasible subgames of the prescribed start tested.

### Open-question and prior-result boundaries

The five new selected declarations are applications of Cardozo's example. A bounded primary-source review did not find a separately worded open existence conjecture for their precise classes. We do not add these as five further open questions in the headline count. The sources below distinguish closely related existence questions.

| New consequence | Scope of the related literature |
| --- | --- |
| Eventually constant binary stage rewards | The existing deterministic unit-prize counterexample allows periodic realized prizes. This additional example has eventually constant realized rewards and concurrent stochastic transitions. The broad stochastic-game ordinary equilibrium questions concern a different incentive requirement. |
| Büchi | No exact scope-matched open problem was identified. General Borel-payoff subgame-perfect nonexistence was previously established by [Flesch et al. (2014), Example 6](https://doi.org/10.1007/s00182-014-0412-3). |
| Co-Büchi | No exact scope-matched open problem was identified. |
| Two-priority parity | No exact scope-matched open problem was identified. The two-priority parity case is equivalent to the Büchi event with priority zero as the good set. |
| Mixed reachability and safety | [Econ-25](https://we-solve.github.io/problems/subgame-perfect-equilibrium-in-concurrent-reachability-games/) and [Rajasekaran–Vardi, arXiv:2503.14690v7](https://arxiv.org/html/2503.14690v7) ask about two-player pure reachability. [Econ-79](https://we-solve.github.io/problems/pure-positional-equilibria-in-multiplayer-reachability-games/) and [Econ-100](https://we-solve.github.io/problems/pure-positional-equilibria-in-multiplayer-safety-games/) ask about pure positional ordinary Nash equilibria in deterministic turn-based arenas. Our example has five players and mixed objectives. |

Related positive results in turn-based deterministic arenas are discussed in [Alluwaym, Main and Schewe (2026), Theorem 10 and §5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol386-mfcs2026/html/LIPIcs.MFCS.2026.85/LIPIcs.MFCS.2026.85.html). The multiplayer concurrent stochastic games studied by [Kwiatkowska, Norman, Parker and Santos (2020), §4, Assumption 1](https://www.dcs.gla.ac.uk/~gethin/papers/qest20.pdf) require that the objective be resolved by a finite prefix almost surely under every profile. In our example, all players can wait forever at the live state, and success or failure can still change at every finite surviving prefix. The eventual state and payoff constancy property of the counterexample permits this behavior.

The earlier 2014 paper is a deterministic perfect-information Borel-payoff counterexample with real payoff vectors, with the gain threshold independent of the tolerance. It establishes general Borel subgame-perfect nonexistence already. The present claims are narrower explicit finite stochastic-game corollaries. The 24 individually selected headline refutations remain exactly those listed above.


## Deterministic qualitative counterexamples with seven players

The five-player stochastic lottery can be implemented with deterministic transitions using two additional strategic players. We construct the auxiliary matching game and control the error at a fixed positive tolerance, using the existing normalized quitting-game obstruction. The related deterministic implementation of terminal lotteries by simultaneous modular actions appears in [Bouyer, Markey and Stan, *Mixed Nash Equilibria in Concurrent Terminal-Reward Games* (2014), §3.3 and §7, Figure 10](https://doi.org/10.4230/LIPIcs.FSTTCS.2014.351). This antecedent concerns exact ordinary equilibrium and constrained existence. The present construction establishes a quantitative subgame-perfect nonexistence result against all independent behavioral profiles and deviations, including profile-null histories.

### Integer schedule and game

Let $w_i(S)$ be the normalized prize in the preceding section, including $w(\varnothing)=(1,0,0,0,0)$. The formalization chooses
$$
 m=2\prod_{S,i}\operatorname{den}(w_i(S)),\qquad K_{S,i}=m w_i(S).
$$
Here denominators are those of the rational normalized receipts, with $m$ a finite positive integer. The code defines each $K_{S,i}$ using the rational numerator and the quotient of $m$ by its denominator. [RationalPrizeDenominator.lean](RationalPrizeDenominator.lean) proves $m\ge2$, $0\le K_{S,i}\le m$, and the exact equality of its ratio to $w_i(S)$. All proofs use symbolic finite sums and divisibility.

There are seven players, the original five and two auxiliary players $A$ and $B$. At the live state only the original players have a choice between wait and quit. The auxiliaries have singleton actions. Unanimous waiting deterministically continues at the live state, and each nonempty quit set $S$ deterministically enters a one-stage auxiliary game indexed by $S$. The original players have singleton actions there. Auxiliaries $A,B$ independently choose $a,b\in\mathbb{Z}/m\mathbb{Z}$. The deterministic successor is a permanent state labeled by $(S,a,b)$, with only singleton actions. The binary terminal labels of the original players are
$$
 g_i(S,a,b)=\mathbf{1}_{\{(a+b)\bmod m<K_{S,i}\}} .
$$
Player $A$ receives one if $a=b$ and zero otherwise. Player $B$ receives one if $a\ne b$ and zero otherwise. The live and auxiliary states give the original core player 0 reward one, the other original players reward zero, and both auxiliary players reward zero. These transient labels make the mixed safety and reachability objectives consistent with prefix history.

The game, its deterministic transitions, finite action sets, product action laws, feasible live and exit histories, unilateral deviation lift, and almost-sure eventual state constancy are checked in [DeterministicQualitativeGame.lean](DeterministicQualitativeGame.lean). In particular, any canonical exit history after $n$ waits and a prescribed nonempty quit set is feasible, independently of the strategy profile's probability of that history. All canonical live and exit histories start at the specified live state.

### Quantitative matching enforcement

Fix such a feasible auxiliary history, and write the actual two mixed action distributions as $p,q$ on the cyclic group with $m$ elements. Let
$$
 U=\sum_j p_jq_j
$$
be the matching probability. The two auxiliary players' expected terminal payoffs are $U$ and $1-U$. The pure deviations to each residue give the inequalities
$$
 q_j\le U+\eta,\qquad U\le p_j+\eta
$$
for any profile satisfying terminal subgame incentives at tolerance $\eta$. Summing the second inequality yields $U\le 1/m+\eta$, and hence $q_j\le 1/m+2\eta$ for every $j$. For any subset $T$ of residues,
$$
 q(T)-\frac{|T|}{m}\le 2m\eta.
$$
Applying this inequality to the complement and using total mass one gives the opposite bound. Thus the total variation distance from uniform is at most $2m\eta$. Translation by a fixed $a$ is a permutation of the residues, and exactly $K_{S,i}$ translated residues belong to $\{0,\ldots,K_{S,i}-1\}$. Conditional on each $a$, and then averaging over the independent distribution $p$, the absolute error in the original player's expected terminal reward from $K_{S,i}/m$ is at most $2m\eta$. The algebra and cyclic initial-segment counts are proved in [MatchingGameBound.lean](MatchingGameBound.lean). The checked pure-deviation payoff identities and the gadget error for the actual history-dependent strategy profile are in [DeterministicQualitativeIncentives.lean](DeterministicQualitativeIncentives.lean).

### Full-history transfer

Let $B=2m\eta$. For any fixed actual profile, read the original players' prescribed distributions at the canonical live histories. This is a genuine quitting calendar, since the two auxiliary players have forced actions before the exit. Every source deviation by an original player extends to its actual behavioral deviation using the prescribed calendar replacement at each live date and the forced action elsewhere. Projection commutes with this unilateral revision. A revision of an original player's strategy does not change either auxiliary player's distribution at any fixed feasible auxiliary history. In particular, the approximate gadget bounds remain valid for every auxiliary history reached after an arbitrary such deviation, whether originally reached or not.

For each original player, at every canonical live history, compare the actual expected terminal payoff with the normalized quitting-calendar payoff. The finite-date expected reward in the enlarged game is obtained as the difference of consecutive finite-horizon expected sums. After a live decision, the next state is live or auxiliary, both with the same core label $w_i(\varnothing)$. After a nonempty quit and one additional stage, the terminal state has been reached. Hence the expected reward at continuation date $k+1$ agrees with a truncation of the calendar after $k$ potential exits, except that every exit term uses the actual expected auxiliary-game payoff at that exit history. The residual survival term equals the normalized perpetual reward. Each exit term's approximation error is at most $B$ and the nonnegative exit probabilities sum to at most one. Equivalently, the recursion preserves the uniform $B$ bound because the continuation and exit coefficients sum to one. The error does not accumulate with the horizon. Eventual state constancy and bounded convergence pass this inequality to the actual expected terminal payoff. The same proof applies after every lifted deviation. [DeterministicQualitativePayoffs.lean](DeterministicQualitativePayoffs.lean) checks the exact finite-date, gadget expectation, core-revision invariance and live approximation lemmas.

The binary state-reward criterion transfers by pathwise and expected-average convergence, with uniform horizon inequalities passed to the limit for each fixed deviation. Normalized discounted limits follow by Abel summation. For the Büchi, co-Büchi and two-priority parity objectives, the satisfaction event is the label of the eventual fixed state. For mixed reachability and safety, only player 0 has the safety objective. Its good set includes the live and auxiliary states. The other six have reachability objectives and those states do not meet their targets. Every tested live or auxiliary history has an all-live recorded prefix. If a trajectory ever enters a permanent state it stays there. Therefore the full-prefix safety and reachability event probabilities equal the corresponding expected permanent reward at every tested history. These identities are proved in [DeterministicQualitativeObjectives.lean](DeterministicQualitativeObjectives.lean).

Suppose the seven-player game satisfied the prescribed-start subgame-perfect criterion at tolerance $\eta$. The actual terminal incentive comparisons at the feasible auxiliary histories enforce the gadget bound. At every source live history, for each original-player deviation, the two payoff approximation errors and the actual terminal incentive inequality give
$$
 U^{\mathrm{source}}_{i,\mathrm{dev}}-U^{\mathrm{source}}_{i,\mathrm{hon}}
 \le \eta+2B=(1+4m)\eta .
$$
Let $\delta=\varepsilon_*=1/(2\cdot10^{14}\cdot1000001)$ be the earlier normalized terminal obstruction and take $\eta=\delta/[2(1+4m)]>0$. The source gain would be at most $\delta/2$, contradicting the normalized nonexistence result at tolerance $\delta$. This argument uses only subgame tests at histories feasible from the single live initial state. It permits every behavioral profile, unrestricted unilateral deviations, and the original horizon-uniform and discount-uniform comparisons. The game has deterministic state transitions and awards binary state rewards to all seven players. Multiple players may receive one simultaneously. The five selected declarations in [DeterministicQualitativeCounterexamples.lean](DeterministicQualitativeCounterexamples.lean) explicitly restrict the number of players to seven and certify counterexamples with only deterministic transitions, even from a prescribed initial state.

### Further literature boundaries

The prior matching-pennies and modular lottery construction of Bouyer, Markey and Stan (2014) is credited above. A bounded source review found no separately posed existence question matching exactly the present fixed-positive-tolerance deterministic concurrent qualitative SPE claims. The original 24 headline all-start refutations remain the same. Neither the five-player stochastic qualitative consequences nor the seven-player deterministic consequences enter that headline count.

Solan's [2018 MathOverflow discussion](https://mathoverflow.net/questions/313977/a-community-effort-equilibrium-in-quitting-games) also asks about terminating orbits in a binary-game continuation correspondence. In the original Cardozo table, $b=r(\{0\})=(0,2,201/200,20,2)$ gives a constant local equilibrium orbit. Player 0 quits with probability one, receives zero and would also receive $b_0=0$ by waiting in the one-date continuation game. Each rival prefers its solo-0 receipt to the joining receipt of one. This produces $b$ exactly at each date and satisfies the exact one-date comparisons. Against the same all-wait rivals, however, player 0 can genuinely wait forever in the original dynamic game and receive its strictly positive perpetual payoff. Accordingly the example does not refute the orbit-existence question. The published theorem in [Solan and Vieille (2001), Propositions 2.4 and 2.6](https://www.math.tau.ac.il/~eilons/quitting19.pdf) includes a stationary-equilibrium alternative and specific payoff assumptions. The ordinary quitting-game existence question is also addressed positively by Cardozo, Appendix B, Proposition 2.

[Kuipers, Flesch, Schoenmakers and Vrieze (2016)](https://doi.org/10.1007/s00182-015-0502-x) conjecture subgame-perfect existence for finite perfect-information stochastic games under average evaluation. Their model grants just one player the active decision at each state. Our game is concurrent at its live and auxiliary states. Thus deterministic transitions here are compatible with their different perfect-information question. The Econ-25, Econ-79 and Econ-100 distinctions in the preceding section also still apply. In particular, the mixed reachability–safety instance does not give seven pure reachability objectives or seven pure safety objectives.
