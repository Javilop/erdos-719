# Replacing the numerical induction in *Forest covers of triples and four-sets*

Javi Lopez with OpenAI Codex (GPT-6) · 25 December 2026

This note gives a direct proof of Theorem 1 of [*Forest covers of triples and four-sets*](https://github.com/Javilop/erdos-719/blob/7dd9c74ea325a9ff8d240f1d1cd788add3c09bac/supplements/forest-covers/paper.tex#L60-L69). It retains Sections 2–5 of the paper. Section 6 of this note supplies direct two-leaf arguments, and Sections 2–5 of the note replace the turn graph and numerical induction of the original Sections 8–17. The complete proof, including the retained ingredients, is formalized in [Lean](ApexAudit.lean).

**Theorem.** Let $\mathcal F$ be a nonempty finite family of triples. Suppose there is a point $a$ and a forest $D_0$ avoiding $a$ such that every triple missing $a$ contains an edge of $D_0$. Then some nonempty packing of $m$ triples has its entire touching neighbourhood covered by at most $2m$ pairs. Iteration gives $\tau\le 2\nu$.

## 1. Data used from Sections 2–7

A row is a triple and a label is a pair. Two rows touch if they have a common label. A packing consists of pairwise non-touching rows. A reduction is a nonempty packing and at most twice as many labels covering every row touching the packing. Suppose a family satisfying the hypothesis of Theorem 1 has no reduction. Restrict its covering forest to the points occurring in rows.

We use the following data. The apex is $a$. The point $y$ has one non-leaf neighbour $c$ in the covering forest, and a nonempty set $X$ of leaf neighbours. Remove $y$ and $X$ from the forest, leaving a forest $D$ which contains neither $a$ nor any of the removed points. No triple contains two members of $X$. Every row containing $y$ and missing $X$ is $yij$ with $ij$ an edge of $D$ or incident to $a$ or $c$.

For each $x\in X$, the rows through $x$ are obtained by adjoining $x$ to the edges of its link, of one of these two forms.

* **Short.** A path $u,z,w$ in $D$, all six edges between its vertices and $\{a,y\}$, and $ay$. At most one of $az,yz,ay$ may be missing.
* **Long.** A path $u,z,r,s,w$ in $D$, together with the eight edges from $\{a,y\}$ to $\{u,z,s,w\}$. Neither $yuz$ nor $ysw$ is a row.

Here and below endpoints mean $u,w$. The endpoint sets of different paths are disjoint. No two short paths share an edge. Neither terminal edge of a long path occurs in any other path. When a short path shares an edge with a long path, the short middle lies next to the long middle. In particular that short middle belongs to $G=\Gamma_y$.

We also use two facts from Section 2 for the link $G=\Gamma_y$. It has as vertices exactly the points in rows through $y$, apart from $y$ itself.

1. For every nonempty independent set $I$ in $G$ one has $|N_G(I)|>|I|$.
2. The order of $G$ is at least five. At order five its complement is a matching.

These are all the inputs. We will prove only the parts of Lemma 5 just stated, and do not need Lemma 6.

## 2. Two forests and a matching

Put $p=|X|$ and let $\ell$ be the number of long paths. Write $O=V(G)\setminus(X\cup\{a,c\})$. Let $B$ be the union of the edges of $G[O]$ and all the path edges. This is a subforest of $D$. Write $\delta=1$ if $c$ belongs to a path and $\delta=0$ otherwise.

Call a path vertex *absent* if it lies outside $O\cup\{c\}$. Such a vertex can only be the middle of a path. On a short path $u,z,w$ an absent middle $z$ implies that $xyz$ is missing, so $xya$ and $xaz$ are present.

For each distinct absent middle of a short path choose just one such short leaf $x$. Put the chosen leaves in $H$ and write $h=|H|$. Put
$$
V=O\cup H,\qquad n=|V|,\qquad T=G[V].
$$
The graph $T$ is a forest. Indeed it is obtained from $G[O]$ by including the two edges of the selected short paths with the absent middle renamed $x$, omitting any edge at $c$. The renaming is injective, and all edges before renaming belong to $D$. There are no additional edges in $T$, since $xyz$ is missing and no two leaves occur in one row.

Let $m$ count the long paths with an absent middle, allowing repetitions of that middle. Then $m\le\ell$. Counting the vertices available to $B$ gives
$$
|B|\le n+m+\delta-1. \tag{1}
$$
This bound includes a point even if no selected edge uses it. At least one edge is present since $X$ is nonempty.

Take a maximum matching of size $k$ in $T$ and a vertex cover $C$ of size $k$. The latter exists by the elementary forest argument of Section 3. Every edge of the matching joins $C$ to the independent set $I=V\setminus C$. Put $d=n-2k$.

**Matching observation.** We may forbid any one point of $(X\setminus H)\cup\{a,c\}$ and still match every point of $I$ in $G$ to distinct points of $C\cup(X\setminus H)\cup\{a,c\}$, using every point of $C$.

Indeed every nonempty subset of $I$ has at least one more neighbour than its size. Deleting the forbidden point still leaves Hall's condition. Start with the matching saturating $C$ above and augment on the bipartite graph until $I$ is saturated. Each augmentation preserves saturation at every previously matched vertex. Equivalently, compare to any matching saturating $I$ and reverse an alternating path starting at a missed vertex of $I$. If $I$ is empty there is nothing to augment.

Write $J$ for the $k$ matched edges going to $C$, and $R$ for the $g$ matched edges going to $\{a,c\}$. The other $d-g$ matches go to $X\setminus H$. Temporarily discard these other matches. In particular, if we forbid one specified $x_0\in X\setminus H$ we have

$$
g\ \ge\ d-(p-h)+1. \tag{2}
$$

If $H=X$, simply use $g=d$.

## 3. The basic construction

We measure a choice of packed rows and payments by its **score**, twice the number packed minus the number paid. We will give a nonempty packing and cover its whole touching neighbourhood. We always pay every pair in a packed row that avoids the centres $X\cup\{y\}$. Thus a contact outside these stars is automatically covered.

Reserve two payments for $ya,yc$ and one for each edge of $B$. For each edge $ij$ of $J\cup R$ pack $yij$. The following lower bound on the final score is the main estimate.

$$
2k+g+p+\ell-|B|-2. \tag{3}
$$

To see this, first consider the edges in $J\cup R$ missing $H$. Each edge from $J$ is already paid in $B$, giving two units. Each edge from $R$ costs at most one extra payment for the edge itself, giving at least one unit. If such an edge lies in $B$, we have **one extra unit**. These rows cover all obligations at $y$ away from the leaves, since a row $yij$ missing $X$ either contains $ya$ or $yc$, or has $ij\in B$.

For a leaf $x$ unmatched by $J\cup R$, do the following.

* On a short path, orient it as $u,z,w$ so that neither $uz$ nor $aw$ belongs to $J\cup R$. Such an orientation exists. If one path edge is used, choose the other, pairing the remaining endpoint with $a$. That endpoint is already matched and cannot be matched again. If neither path edge is used, at most one endpoint is matched to $a$. Pack $xuz,xaw$ and pay $xa,xy,aw$ in addition to the reserved path edges. This gives one unit.
* On a long path pack $xuz,xsw$ and pay $xa,xy$ in addition to the reserved path edges. Neither terminal edge may be used by a packed row at $y$, by the long-path restriction. This gives two units.

All the rows at such $x$ are covered. These choices do not reuse an outside pair at different leaves. A chosen short edge is used by no other short path or long terminal edge. It may also occur as an interior edge of a long path, but no such interior edge is packed in this construction. The long terminal edges are private and distinct endpoints give distinct pairs with $a$.

It remains to account for a matched $x\in H$, with path $u,z,w$. Since $z$ is absent, neither path edge is on a different path, even as a long interior edge. Neither belongs to $G[O]$. Release the two reserved payments for these edges. There are two possibilities.

* If the matched row is $xyu$ (reversing the path if necessary), also pack $xaz$ and pay $az,xu,xw$. The pair $ya$ is already reserved. This covers the star, since $xyz$ is absent. The net score of the two rows is one, enough for the two units of a $J$-edge plus the leaf unit minus the two released payments, and more than enough for an $R$-edge.
* If the matched row is $xya$, also pack $xuz$ and pay $xa,xy,uz,xw$. The pair $uz$ is available because $z$ is absent. The path rows are covered by $uz,xw$ and all the others by $xa,xy$. The net score is zero, exactly enough for an $R$-edge plus the leaf unit minus the two released payments.

For the first choice, the pairs $az$ are all distinct because we put only one leaf per absent middle into $H$. They conflict neither with a packed row at $y$ nor with another pair at an endpoint, since $z$ is absent. All contacts and costs are now accounted for, proving (3). At least one row is packed since $X$ is nonempty.

## 4. Consequences of the count

If $H=X$, (1) and $g=d$ give a score at least $p-1-\delta$ since all paths are short. The only possible deficit occurs at $p=1,\ \delta=1$. We treat this later.

Otherwise forbid one $x_0\in X\setminus H$. By (1)–(3) the score is at least
$$
h+\ell-m-\delta.
$$
Only the case $h=0,\ \ell=m,\ \delta=1$ remains, with a possible deficit of one. In particular every long middle is absent. We may assume (1) is tight and that no edge of $R$ is in $B$, since either saving of one unit suffices.

If there is a long path, choose one and orient it so that $aw$ is free. Replace its two packed rows by $xuz,xrs,xaw$ and add $aw$ to the payments. The new edge $rs$ is available because $r$ is absent. No chosen terminal edge can coincide with $rs$. A short path using $r$ would have to use it as an absent middle, contrary to $h=0$. Also $rs$ cannot be in $G$. This gains one unit.

We can therefore suppose all paths are short. If $p\ge2$, fix a path at $x$ containing $c$ and forbid a **different** leaf $x_0$ when choosing the matching. A saving from an edge of $R$ in $B$ would still suffice for this choice of forbidden leaf. If $x$ is also missed by that matching then (2) improves by one. Otherwise, restore its discarded match, say $xv$. It has $v\in O$ and provides a row $xyv$. We can improve the basic choice at $x$ by one unit.

* If $v$ is an endpoint, pack $xyv$ and the row at $x$ on the opposite path edge. The latter edge is free. For $c$ in the middle the edge contains $c$. For $c$ an endpoint, the opposite edge also contains $c$ since $v\ne c$. In both cases an edge of $R$ in $B$ has already been excluded. Pay $xy,xa$ and keep both path payments. This contributes two units in place of one.
* If $v$ is the middle, write the path as $c,z,w$ with $v=z$. Pack $xyz,xac$. Pay $ac,xz,xw$ and keep the payment for $zw$, releasing $cz$. The pairs $yc,ya$ are already reserved. The only affected row at $y$ away from $X$ that could lose its cover is $ycz$, which contains $yc$. This again saves one unit.

The pair $ac$ in the latter choice is available because $c$ is an endpoint of this path and no other, and $R$ only uses edges from $O$ to $\{a,c\}$ here.

It remains to consider a **single short path containing $c$**.

## 5. The remaining single short path

Here $X=\{x\}$. Put $T=G[O]$ and $n=|O|$ again, **without** adding $x$ even if its middle is absent. Let $k$ be the matching number of $T$, $d=n-2k$ and $b=n-|T|$, the number of components counting isolated vertices. Here and below $|T|$ counts edges. There is at least one endpoint in $O$.

Apply the matching observation, specifying the forbidden point below. Let $J$ be the internal matching, $R$ the edges to $\{a,c\}$ and $g=|R|$. Thus $g=d$ unless a point of $O$ is matched to $x$, when $g=d-1$. Pack the rows at $y$ on $J\cup R$ and pay the edges of $T$, the edges of $R$, and $ya,yc$. This has score at least
$$
2k+g-|T|-2=b-2-(d-g).
$$
Every row at $y$ away from $x$ is covered. For the remaining star at $x$ we count only additional rows and additional payments.

### 5.1. The middle is $c$

Write the path as $u,c,w$. Its endpoints lie in different components of $T$, so $b\ge2$. Equivalently, adding $uc,cw$ to $T$ uses one new vertex and leaves a forest, proving the bound by counting.

Forbid $t=a$ if $xya$ is present and $t=c$ otherwise. Thus $xyt$ is present.

* If the matching uses $x$, it matches $x$ to an endpoint, say $u$. Pack $xyu,xac$ at $x$ and pay $xu,xw,ac$, gaining one unit as required. If $xac$ is missing, then $xya$ is present, so $a$ was forbidden. Replace $xac$ by $xaw$ and $ac$ by $aw$. The mixed rows use $ya,yc,xu,xw$ and all other rows are covered.
* If $x$ is unused, let $s$ be the other exceptional point in $\{a,c\}$. Orient the path so that $su$ is free, which is possible since at most one matching edge uses $s$. Pack $xyt,xsu$ and pay $xt,xy,su,xw$. These payments cover the entire star. The additional score zero suffices since $g=d$.

### 5.2. An endpoint is $c$

Write the path as $c,z,w$ and set $e=zw$. Forbid $x$, so $g=d$.

An edge of $T\setminus J$ can be paid by $yt$ for either endpoint $t$ in place of the edge, provided the edge is not needed for a row at $x$. Two such edges with a common endpoint give a saving of one unit. If all of $T\setminus J$ is available for this change and its edges are disjoint, then $T$ is the union of two matchings. A connected such forest is a path.

If $e\notin J$, pack $xac,xzw$ and pay $ac,zw,xz,xw$. This has additional score zero, or one if $e\in T$ because then $zw$ was already paid. If $e\notin T$ and $z\in O$, then $z$ and $w$ are in different components, so zero suffices.

If $e\in J$, pack $xcz,xaw$ and pay $cz,aw,xa,xy$. This again has additional score zero. Here $aw$ is free since $w$ is already matched to $z$.

In the remaining cases $T$ is connected, and either $z$ is absent or $e\in J$. We need an additional score of one. No edge of $T\setminus J$ is needed at $x$, so we may assume that $T$ is a path and $d\le1$ by the savings above. Indeed a maximum matching of a path on $n$ vertices has size $\lfloor n/2\rfloor$.

**Absent middle.** The row $xyz$ is missing. At least one of $a,c$ is unused in $R$. If $c$ is free, pack $xyc,xaz$ and pay $az,xc,xw$. If $a$ is free, pack $xya,xcz$ and pay $cz,xa,xw$. Both plans give one unit.

**Selected edge $e$.** If $a$ is free and $xya$ is present, pack $xya,xcz$ and pay $cz,xa,xy$. This works since $zw$ is already paid.

If $a$ is absent from $G$ the payment for $ya$ is unnecessary and the extra unit is already found. If $xya$ is absent and $d=1$, we can arrange that $c$ is free. Indeed the odd positions in the path $T$ form an independent set of size $k+1$. Some odd position must have a neighbour at $a$. Otherwise these positions together with $a$ have at most $k+2$ neighbours, namely the even positions and $c,x$, contrary to strict expansion. Expose that odd position in a maximum matching and match it to $a$. If this removes $e$ from $J$ or gives consecutive edges outside $J$, the preceding arguments apply.

If $xya$ is present but $a$ is occupied, then $d=1$ and $c$ is already free. Thus it suffices to treat the case where $c$ is free. If $T$ has more than two vertices there is a residual path edge incident to $z$ or $w$ since $e\in J$. Use its payment for $yz$ or $yw$, respectively.

* With $yz$ paid, pack $xyc,xaz$ and pay $az,xc,xw$. If $xaz$ is missing, replace it by $xaw$ and replace $az$ by $aw$.
* With $yw$ paid, pack $xyc,xaw$ and pay $aw,xz,xa$.

Each plan gains one unit. In both, $z,w$ are matched to each other, so $az,aw$ are free.

Finally suppose $T$ consists of the edge $e$ alone. The only case left has $xya$ missing. The link $G$ has at most five vertices. It has at least five by Section 2, and its complement is a matching. Since $xa$ is missing, $ac$ is present in $G$. Add $yac$ to the packing and pay $ac$. This provides the extra unit alongside $xcz,xaw$ from the selected-edge construction.

This finishes the reduction and contradicts the assumption in Section 1. It remains to justify the two-leaf inputs and the choice of parent.

## 6. Direct constructions for the two-leaf inputs

Here we derive the facts used above from the link descriptions of Sections 2–5. There is no need to enumerate possible identifications of the two paths. In this section the forest before pruning is $D_0$.

For a leaf $x$, a prescription $(M,C)$ means to pack $x+M$, where $M$ is a matching in its link, and pay the edges in $M$ and the pairs $x+C$. We use no more than $|M|$ additional payments per leaf on average. For two leaves the matchings below use neither leaf as a vertex and have disjoint edge sets. Thus the packed rows do not touch. All their pairs outside the two leaves are paid. We check coverage within the two stars.

### 6.1. Nonadjacent leaves

Suppose nonadjacent leaves $x,x'$ with parents $b,d$ occur together. Each lies on the other's path by Lemma 3 and must be an endpoint since it is a leaf of $D_0$. Consequently the paths begin $x',d$ and $x,b$, and $b\ne d$. The shared rows are precisely $xx'h$ for $h\in K=\{a,b,d\}$.

On the first side a short path is $x',d,u$. After the mixed rows are left out, its link has all three edges from $u$ to $K$ and at least two of the three edges within $K$. A long path is $x',d,r,s,w$. Its link after leaving out the mixed rows has $ad,bd,dr,rs,sw,as,aw,bs,bw$. Use primes for the second path.

* **Two short paths.** Choose distinct available edges $e,f$ of $K$, one on each side. In each matching take its chosen edge together with the edge from its own final endpoint to the point of $K$ left over. Take $C=\{u\}$ and $C'=\{u'\}$. Pay also $xx'$ and the third edge of $K$. This uses four payments beyond the four matching edges. The points matched to $u,u'$ are distinct even if $u=u'$.
* **One short and one long.** Let the second be long. Put $M'=\{ab,r's',dw'\}$ and $C'=\{a,b,s'\}$. Choose an available edge $e\ne ab$ of $K$ for the short matching, completing it as above. Put $C=\{u,d\}$. Every edge of $K$ except $ab$ contains $d$, and $C\cup C'$ contains all of $K$. On the long side all edges apart from the matching are incident to $a,b,s'$.
* **Two long paths.** If $rs\ne r's'$ take
  $$
  M=\{bd,rs,aw\},\quad C=\{b,d,s\},\qquad
  M'=\{ab,r's',dw'\},\quad C'=\{a,b,s'\}.
  $$
  If $rs=r's'$ take
  $$
  M=\{ad,rs,bw\},\quad C=\{a,d,s\},\qquad
  M'=\{br',as',dw'\},\quad C'=\{b,s',w'\}.
  $$
  In the second choice $r'\ne w$ since $r'\in\{r,s\}$. The matchings are therefore disjoint in edges also in this case. Again $C\cup C'$ contains $K$ and every remaining edge of either side meets its own payment set.

This proves Lemma 4. The forest $D_0$ has an edge. Otherwise removing $a$ from any active non-apex link would leave a forest, contrary to Lemma 3. Take a leaf. By Lemma 4 its path contains no leaf other than a possible neighbour of the chosen leaf. That neighbour is an exceptional point and hence lies outside the path. Thus the path survives deletion of all leaves. Hence the pruned forest has a component with an edge. Take a leaf $y$ in such a component, with remaining neighbour $c$. It had at least one leaf neighbour in $D_0$. Their set $X$ is nonempty and their paths lie in $D_0-(X\cup\{y\})$, as required in Section 1 above.

### 6.2. Two leaves with the same parent

Now the two exceptional points in both links are $a,y$. For each of the following prescriptions a displayed payment set $C$ covers all incident edges of the corresponding star except for edges paid directly by one of the two matchings. The rows never contain both leaves by the preceding argument.

**Common endpoint.** Orient both paths to start at a common endpoint $u$. On the first path, with last endpoint $w$, use $yu,aw$ in the matching. For a short path $u,z,w$ use $C=\{z,y\}$. For a long path $u,z,r,s,w$ add either $zr$ or $rs$ to the matching and use $C=\{z,s,y\}$. The only other edge needed is $au$. On the second path interchange $a,y$, supplying $au$ and receiving $yu$. If both paths are long, choose distinct added edges. The matching edges at $a$ and $y$ are distinct since a last endpoint differs from $u$. This is a reduction. Hence the endpoint sets are disjoint.

**A shared terminal edge of a long path.** Write this long path $u,z,r,s,w$, with shared edge $uz$. The first matching uses one of the following prescriptions. It receives $uz$ from the second matching.

| Edge supplied by the first | $M$ | $C$ |
| --- | --- | --- |
| $az$ | $uy,az,sw$ | $r,a,y$ |
| $au$ | $au,zr,sw$ | $r,a,y$ |

The second path cannot have endpoint $u$. Orient it as in this table.

| Second path | Edge received | $M'$ | $C'$ |
| --- | --- | --- | --- |
| $z,u,t$ | $az$ | $zu,at$ | $u,y$ |
| $z,u,q,t,v$ | $az$ | $zu,yt,av$ | $u,t,y$ |
| $q,u,z,v,t$ | $au$ | $qy,uz,at$ | $q,v,y$ |
| $q,z,u,v,t$ | $az$ | $qy,zu,at$ | $q,v,y$ |

For the first path, all edges apart from $uz$ and its matching meet $r,a,y$. On the second path the payments at $y$ and the listed path vertices leave just the matching and the incoming edge. The second matching uses only the one path edge $uz$. Its edges at $a,y$ differ from those in the first matching by distinctness within the second path. This excludes every shared terminal edge of a long path.

**A shared edge between short paths.** By disjointness of endpoints the paths can be written $u,z,w$ and $z,u,t$, with $u,z,w,t$ distinct. If possible choose distinct $A,B$ in $\{a,y\}$ with $zA$ present in the first link and $uB$ present in the second. Take
$$
M=\{zA,wB\},\quad C=\{z,A\},\qquad
M'=\{uB,tA\},\quad C'=\{u,B\}.
$$
The only other edge needed by each is supplied by the opposite matching. If this choice is impossible, both middles have just the same one exceptional neighbour $B$. Write $A$ for the other. Take
$$
M=\{uA,zB\},\quad C=\{w\},\qquad
M'=\{uB,zA\},\quad C'=\{t\}.
$$
Pay also $uz$ and $ay$. All four edges from $u,z$ to the exceptional points are now paid. The two remaining payments cover the shared path edge and the exceptional pair.

**A short path meeting a long interior.** A short path $u,z,t$ cannot occur alongside a long path $v,u,z,s,w$. Indeed take
$$
M=\{au,zt\},\quad C=\{a,y\},\qquad M'=\{yv,uz,aw\},\quad C'=\{v,s,y\}.
$$
The short choice needs only $uz$, the long one only $au$. These are supplied by the opposite matching, and the two matchings are disjoint in edges even if $t=s$. Consequently the only possible orientation of a common edge has the short middle **next to** the long middle. This vertex has an edge to $y$ in the long link and hence is active in $G$. This is what permits the release of both payments for a matched short leaf of $H$ in Section 3.

This proves all the path disjointness statements needed in Section 1. Together with Sections 2–5 of the original paper the argument gives the triple reduction without finite search or numerical induction.
