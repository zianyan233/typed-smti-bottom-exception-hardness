# A single bottom exception already makes typed Max SMTI W[1]-hard

## Question and conclusion

The bottom-of-list question in [Dagstuhl 25342 §4.6, p.43](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume15/issue08/25342/DagRep.15.8.29/DagRep.15.8.29.pdf#page=15) concerns the setting of [Meeks and Rastegari, §5 and conclusion, preprint](https://arxiv.org/pdf/1708.04109#page=22). Fix a partition into types on both sides of a bipartite market. Each type has a weak preference order on some acceptable opposite types, without further refinements. An individual can move at most one named candidate to the very bottom of the acceptable list. Every acceptable partner beats being unmatched. A blocking pair requires two strict improvements; the absence of such a pair is weak stability. The parameter is the total number of types, not the number or identity of the named candidates.

**Theorem.** Deciding whether such an instance has a *perfect weakly stable matching* is W[1]-hard parameterized by the total number of supplied types. The same holds for maximizing the cardinality of a weakly stable matching. All acceptability is reciprocal, all lists are nonempty, and only women use exceptions. Every exception demotes a previously acceptable individual strictly below all remaining acceptable candidates. Thus the reduction also applies to a convention that permits adding a previously absent candidate at bottom. It does not depend on that convention.

This is a parameterized hardness result, not a proof that the problem is NP-hard for a fixed number of types. It rules out an FPT algorithm under FPT ≠ W[1]. The known tractability for a single exception at the **top**, and fixed-type hardness for two arbitrary exceptions, do not settle this case.

## Source and selectors

Reduce from parameterized Clique. Use a simple undirected graph on vertices $0,\ldots,M-1$ with a distinguished ordered edge $e_0$, and target size $k\ge 3$. For $k\ge3$ adding a disjoint edge preserves the answer and supplies $e_0$; for smaller $k$ decide directly and map yes and no respectively to the triangle and the single edge with target 3. Thus $M\ge2$, including when the initial input had no vertices or edges.

Use $I=[k]\times[k]$ selector groups. Each has the same option set
$$
P=[M]_0\times[M]_0\times\{0,1\},\qquad [M]_0=\{0,\ldots,M-1\}.
$$
The last bit supplies duplicate options. A diagonal group $(i,i)$ decodes option $(a,b,z)$ as $(a,a)$. Every other group decodes it as $(a,b)$ if this is an ordered edge, and as $e_0$ otherwise. Write $x_{ij}^0,x_{ij}^1$ for the two decoded coordinates of a chosen option, and $v_i$ for the common coordinate on the diagonal.

The required equations are $x_{ij}^0=v_i$ and $x_{ij}^1=v_j$ for every ordered pair $(i,j)$. A clique supplies choices satisfying them. Conversely, any solution gives an ordered edge $(v_i,v_j)$ for every $i\ne j$, so the $v_i$ are distinct and form a clique. The equations on the diagonal are harmless.

## Comparison channels

For each equation $x=y$ use two channels: $x\ge y$ and $y\ge x$. A channel has two roles, each with a specified selector group and an integer label function on that group's options. The left role creates $M+a$ tester women per option of label $a$, and the right role creates $2M-b$ per option of label $b$. Each such woman names her own option's selector man. The two roles are distinct even when they refer to the same selector. Let $D_c$ be the total tester count in channel $c$. Each option contributes between $M$ and $2M$ per role, so $4M\le D_c\le8M^3$.

Create these agents and type lists; equal ranks indicate indifference. There are no other acceptable partners.

* Each selector group $i$ has one man per option, all of one type. There are $|P|-1$ private high women and one private low woman, in two types, accepting only this group's men and indifferent among them. Each selector man ranks his private highs first, then all testers in all roles of which his group is the owner in one tie, then his private low.
* Channel $c$ has $D_c-3M$ high slot men and $3M$ low slot men, in two types. All accept only channel $c$'s testers, indifferently. Each role gives one tester type. Its base list is high slots of this channel, then the role's selector men, then low slots of this channel, with ties inside each class. Demote the one named selector man to a singleton class strictly below the low slots.

All classes have the advertised numbers of agents and each type has an acceptable partner. In particular, the demotion does not add an edge, and the high slot class is nonempty. Agent names are individual exceptions, never additional types.

## Correctness

In a perfect acceptable matching every private woman of a group must be paired to a distinct selector man of that group. They exhaust that group. Exactly one selector man is paired to his private low; call his option *chosen*. Each channel's slots must go to different testers in that channel and exhaust its testers.

In this forced form, a selector with a private high cannot improve. All slot men and private women are indifferent among every acceptable partner. A tester at a high slot cannot improve. Consequently the only possible blocking pairs are a chosen selector and a tester at a low slot from one of that selector's roles. The selector strictly prefers her to his private low. She strictly prefers him to her low slot exactly when he is **not** her named exception. Hence every low tester must name the chosen man of her role, and this condition is sufficient for stability as well.

If the two chosen labels in a channel are $a,b$, the number of eligible low testers is precisely
$$
(M+a)+(2M-b)=3M+a-b.
$$
So the $3M$ low positions require $a\ge b$. The reverse channel enforces $b\ge a$. Conversely if the labels are equal, put every eligible tester at a low slot and every other tester at a high slot, by arbitrary bijections within these classes. Assign the chosen selector to his private low and biject the remaining selectors to private highs. The preceding blocking-pair analysis proves stability. Thus a perfect weakly stable matching exists exactly for yes-instances of Clique.

## Size and consequence

There are $k^2$ selector groups and $4k^2$ channels, each contributing respectively three and four types, hence at most $19k^2$ types in total. Each side has at most $2M^2 k^2+32M^3 k^2$ people. Even writing every individual list explicitly uses a polynomial number of operations in $M$ times a function of $k$, and the type data and exceptional names are given directly. The reduction has no dependence of the parameter on $M$. A maximum-cardinality solver decides the perfect case by comparison to the side size. This proves the theorem using the standard [W[1]-hardness of parameterized Clique, Downey–Fellows, Corollary 3.2](https://homepages.ecs.vuw.ac.nz/~downey/publications/2.pdf#page=14).
