# Shortest unique substrings over a fixed alphabet: the proofs

This page belongs to [README.md](README.md), which also has the references and the status. Section 1 has the definitions and the theorem, Section 2 a formula for the number of SUSs, Sections 3 to 6 the lower bounds, Section 7 the upper bounds, Section 8 open points.

## 1. Definitions and theorem

All logarithms have base 2. Let T be a word of length n. T[i..j] is the part from position i to position j. A word is *unique* if it occurs exactly once in T. It is *repeated* if it occurs at least twice. For a position p, the *height* λ(p) is the smallest length of a unique word T[i..j] with i ≤ p ≤ j. Each such T[i..j] of length λ(p) is a *SUS for p* (shortest unique substring). Let P(T) be the number of all SUSs, for all positions together. In the paper this is |PS_T|, the number of point SUSs. As SUSs are unique words, we do not distinguish between the word and its place. A *MUS* (minimal unique substring) is a unique word all of whose proper parts are repeated. Every unique word contains a MUS. No MUS contains another one.

Let p_σ(n) be the maximum of P(T) over all words of length n with exactly σ different letters. The conjecture is p_σ(n) = n + σ − 2 for fixed σ.

**Theorem.**

- **(A)** Let β ≥ 2, and let σ = 6 if β = 2, or σ = 4 + 2^β if β ≥ 3. For every v ≥ 2 there is a word with σ letters, of length n = (2β − 1)v(2^{βv} + 1), with P(T) ≥ (3β − 2)v(2^{βv} − 2). So P(T)/n gets as close as we want to (3β − 2)/(2β − 1), which is 4/3 for β = 2.
- **(B)** For every m ≥ 1 there is a word with 3 letters, of length n = 2^{4m−1}(9m + 9) + 3m + 12, with P(T) ≥ (10m − 6)(2^{4m−1} − 2). So P(T)/n gets as close as we want to 10/9.
- **(B′)** For all large n, p_σ(n) ≥ (1 + 1/150)n if σ is 3, 4 or 5, and p_σ(n) ≥ (1 + 1/13)n if σ ≥ 6. "Large" may depend on σ.
- **(C)** There is a constant c > 0 with p_2(n) ≥ n + c·n/(log n)⁴ for all large n.
- **(D)** For fixed σ and n → ∞, p_2(n) ≤ (5/4 + o(1))n, and p_σ(n) ≤ (1 + w/(1 + w) + o(1))n for σ ≥ 3, where w = √(1 − 1/log σ).

So the conjecture is false for every σ ≥ 2 and all large n. For σ ≥ 3 the difference grows in proportion to n. The factor in (D) is about 1.378 for σ = 3 and tends to 3/2 for large σ. The bound (3n − 1)/2 of the paper holds for all alphabets.

## 2. A formula for the number of SUSs

Neighbouring heights differ by at most 1. Indeed, a SUS for p contains p + 1, or it ends at p. In the second case one more letter makes it a unique word that contains p + 1. So λ(p + 1) ≤ λ(p) + 1. The other direction is the same.

Call a MUS *used* if it is a SUS for some position. Let u(T) be the number of used MUSs, and c(T) the number of positions p < n with λ(p) ≠ λ(p + 1).

**Lemma 1.** P(T) = u(T) + c(T).

*Proof.* We show that the SUSs that are not MUSs correspond to the changes of λ. Let I be a SUS for p of length ℓ = λ(p) that is not a MUS. Then I contains a MUS J of smaller length. So J does not contain p. Say J = T[l..r] with r < p. The word T[l..p] is unique, contains p and is a part of I. So I = T[l..p]. Now T[l..p−1] is unique and contains p − 1. So λ(p − 1) = ℓ − 1. If J is on the right of p, then in the same way I starts at p and λ(p + 1) = ℓ − 1.

Conversely let λ(p − 1) = λ(p) − 1. A SUS for p − 1 cannot contain p. So it ends at p − 1, and there is only one. With the letter at p it becomes the word T[p−λ(p)+1..p]. This is a SUS for p and not a MUS. The case λ(p + 1) = λ(p) − 1 is the same from the other side.

Different changes give different SUSs. The change between p − 1 and p with λ(p − 1) < λ(p) gives a SUS that ends at p, so different p give different SUSs. In the same way the changes with λ(q) > λ(q + 1) give SUSs that start at different q. Suppose that I = T[q..p] comes from the change between p − 1 and p and also from the change between q and q + 1. Then |I| = λ(p), and T[q+1..p] is a SUS for q + 1. It contains p and is shorter than λ(p). This is a contradiction. ∎

So P(T) is larger than n if there are more used MUSs than steps with λ(p) = λ(p + 1), up to 1.

## 3. Many letters: counting in binary

**The word.** Let κ = βv and N = 2^κ. Write K = 0, 1, …, N − 1 as a binary number with κ digits s_1 s_2 … s_κ. The *block* B(K) has three parts:

- ψ(K): the first κ − v digits s_1, …, s_{κ−v};
- the *tag* t(K) with v letters. Its letter number i is the β-tuple (s_i, s_{v+i}, s_{2v+i}, …, s_{(β−1)v+i});
- φ(K): the last κ − v digits s_{v+1}, …, s_κ.

There are 2^β tag letters. For β = 2 both ψ and φ are written with 0 and 1. For β ≥ 3 they are written with two different pairs of letters. This gives 6 or 4 + 2^β letters. Let

T = B(0) B(1) … B(N − 1) B(0).

A block has v + 2(β − 1)v = (2β − 1)v letters. This gives the length n in (A).

**Counting fact.** Let x + y = κ with x, y ≥ 0. For K modulo N, the last x digits of K and the first y digits of K + 1 (modulo N) together determine K, and every combination occurs. Indeed, the first y digits of K + 1 say in which interval [q2^x, (q+1)2^x) the number K + 1 lies, and the last x digits of K give K + 1 modulo 2^x. If x + y = κ − 1, then every combination occurs for exactly two values of K.

**Words between two tags.** Consider the stretch from the second letter of t(K) to the last but one letter of t(K + 1). It contains no complete tag, and all words without a complete tag lie in such stretches (or are parts of the start or the end of T; we do not need these).

*Claim 1.* In a stretch, a window of κ − 1 letters shows exactly the last x digits of K and the first y digits of K + 1, for some x + y = κ − 1. A window of κ letters does the same with x + y = κ and x, y ≥ 1.

*Proof.* Let the window start in the tag with letter number i ≥ 2. The remaining v − i + 1 tag letters and φ(K) have together κ − i + 1 letters, and they show exactly the digits s_i, …, s_κ of K. For s_i, …, s_v use the tag letters, for the others φ. As κ − i + 1 ≤ κ − 1, the window contains all these letters. The rest of the window are the first letters of ψ(K + 1). There is one digit for each letter. Let the window start in φ(K) at the digit s_{v+j}. Then it shows κ − v − j + 1 digits of K, one for each letter. Then it shows digits of ψ(K + 1). If it goes on into the tag of K + 1, it contains all of ψ(K + 1), so the digits s_1, …, s_{κ−v}, and the tag letters number 1, …, i add exactly the digits s_{κ−v+1}, …, s_{κ−v+i}. Again there is one digit for each letter. A window that starts after φ(K) has at most κ − 1 letters. Then it shows the first κ − 1 digits of K + 1, and x = 0. A window of κ letters starts at the latest at the last letter of φ(K), so x ≥ 1. By symmetry y ≥ 1. ∎

*Claim 2.* A word of at most κ − 1 letters without a complete tag is repeated, if it lies in a stretch.

*Proof.* A stretch has 2(κ − v) + 2(v − 1) ≥ κ − 1 letters. So the word is a part of a window of κ − 1 letters. By the counting fact this window occurs for two different K. ∎

*Claim 3.* A complete tag t(K) with K ≠ 0 is unique. A window of κ letters in a stretch is unique.

*Proof.* A tag shows all digits of K, and its place in a block is clear, as only tags have tag letters. For the second statement we show that the word shows its place in the block. Then the counting fact gives K. If the window contains a tag letter, it has also a letter that is not a tag letter, as κ > v. So the border between them shows the place. If it contains no tag letter, it lies in φ(K)ψ(K + 1). For β = 2 this has exactly κ = 2v letters. So the window is all of it. It is a longest run of letters 0, 1, and all other runs of 2v such letters have the same place. For β ≥ 3 the window contains the border between φ and ψ, as x, y ≥ 1, and the two parts have different letters. The block B(0) occurs twice in T, but windows of κ letters contain letters of two different blocks. ∎

**Counting.** Let 1 ≤ K ≤ N − 2, and look at the part of T from the last letter of t(K) to the first letter of t(K + 1).

- *Windows.* By Claims 2 and 3 the κ − 1 windows of κ letters in the stretch are MUSs. Each contains the last letter p of φ(K) and the first letter of ψ(K + 1), as x, y ≥ 1. A unique word that contains p has at least κ letters. If it has no complete tag, this is Claim 2. If it contains t(K), it has at least v + (κ − v) letters. If it contains t(K + 1), it has at least 1 + (κ − v) + v letters. So λ(p) = κ, and all these windows are used. The same holds for the first letter p + 1 of ψ(K + 1).
- *Changes.* On the tags λ ≤ v. From the last letter of t(K) to p, λ goes from at most v up to κ. So it changes at least κ − v times. From p + 1 to t(K + 1) it changes at least κ − v times too.
- *Tags.* Every tag t(K) with 1 ≤ K ≤ N − 1 is a MUS by Claims 2 and 3 (v − 1 ≤ κ − 1). By Claim 2 the heights on it are v. So it is used.

All these SUSs are different. For each of the N − 2 values of K we have κ − 1 windows, 2(κ − v) changes and one tag, and one more tag. By Lemma 1,

P(T) ≥ (N − 2)(κ − 1 + 2(κ − v) + 1) = (N − 2)(3β − 2)v.

This proves (A). ∎

## 4. Three letters

For β = 2 a tag letter shows two digits. When we read from the left, ψ has already told one of them. So each tag letter gives one more digit. From the right it is the same with φ. With three letters no single letter can do this. But groups of three letters can.

**The triples.** Let Ω be the set of the 16 triples xyz with letters 0, 1, 2 such that

- y is 0 or 1, and x ≠ z, or
- y = 2, and x and z are 0 or 1.

There are 8 possible beginnings xy, all except 22, and each has exactly two continuations z. Put the beginnings into four pairs with different first letters:

{00, 10}, {01, 11}, {02, 20}, {12, 21}.

Let ψ(xyz) be the number of the pair, written with two bits. If ψ is known, there are two possible x. If x is known too, y is determined, and there are two possible z. The set Ω does not change if all triples are read backwards. So define φ(xyz) = ψ(zyx). If φ is known, there are two possible z, then y is determined, then there are two possible x.

We also use the set Ω′ of all 8 triples of bits, with ψ(xyz) = φ(xyz) = y. Again, if ψ is known, there are two possible x, y is determined, and there are two possible z, and the same from the right.

**Tags.** A tag t is a triple of Ω′ followed by m − 1 triples of Ω. So it has 3m letters, and there are N = 8·16^{m−1} = 2^κ tags, with κ = 4m − 1. Let ψ(t) be the word of the bits ψ of all its triples, and φ(t) the word of all φ. Each has 2m − 1 bits. The first and the third letter of every triple are called *essential*. A tag has 2m essential letters. Let F(t) be the word ψ(t) followed by the essential letters of t, and E(t) the word of the essential letters of t followed by φ(t). Both have κ signs. From what we said about the triples follows

(1) If F(t) is read from the left, every sign has two possible values, whatever came before. If E(t) is read from the right, every sign has two possible values. F(t) determines t, and E(t) determines t. The middle letters are determined too: the middle letter of a triple by ψ(t) and the essential letters up to its left neighbour, or by φ(t) and the essential letters from its right neighbour on.

**The order of the tags.** We need a cyclic order t_1, …, t_N of all tags with the following property.

(2) For all x, y ≥ 0 with x + y = κ, the last x signs of E(t_K) and the first y signs of F(t_{K+1}) together determine K, and every possible combination occurs.

To get it, take a directed graph. Its vertices are the triples (i, e, f) with 1 ≤ i ≤ κ, where e is a possible end of κ − i signs of a word E(t), and f a possible beginning of i − 1 signs of a word F(t). Every vertex has two arrows that leave it. For i < κ add one more sign to f and delete the first sign of e, and go to i + 1. For i = κ the word e is empty. Add one more sign to f. This gives F(t) for one tag t. Go to the vertex (1, e, empty), where e is E(t) without its first sign. By (1) every vertex also has two arrows that arrive. From every vertex one can get to every other one: choose the signs of f so that any wished tag t comes out, then go on with E(t) and choose the next signs. So the graph has a closed walk that uses every arrow once. The arrows from i = κ are the tags, each one once. So the walk gives a cyclic order of the tags. The arrows from i = y < κ are the combinations in (2) with y signs of F, each one once. This is (2). As a consequence, for x + y = κ − 1 every combination occurs for exactly two values of K.

**The word.** Write φ(t_K)ψ(t_{K+1}) = g_1 g_2 … g_{4m−2} and put a 2 into the middle of every pair of bits:

X_K = g_1 2 g_2 g_3 2 g_4 … g_{4m−3} 2 g_{4m−2}.

This has 6m − 3 letters. The bits g are also called essential. Let M_1 = 022220 and M_2 = 002220. The word is

T = M_1 t_1 M_2 X_1 M_1 t_2 M_2 X_2 … M_1 t_N M_2 X_N M_1 t_1 M_2.

Its length is N(3m + 12 + 6m − 3) + 3m + 12, as in (B).

*The markers show the place.* In a tag there are never three letters 2 in a row: 22y and x22 are not in Ω, 222 is neither, and in a run across the border of two triples each triple gives at most one letter 2. In X_K there are no two letters 2 in a row. The markers begin and end with 0. So 2222 occurs only in M_1, and 02220 only in M_2.

**Words between two tags.** A stretch is now the part from the second letter of t_K to the last but one letter of t_{K+1}. The essential letters in it have a simple pattern: if the marker is left out, the distances between neighbouring essential letters are 2, 1, 2, 1, …, as tags and X_K consist of triples whose first and third letters are essential. A stretch has 2m − 1 essential letters in each of the two tags, and 4m − 2 in X_K.

- *Words with at most κ − 1 essential letters in a stretch are repeated.* Such a word is a part of a word W in the stretch with exactly κ − 1 = 4m − 2 essential letters. By (1) the word W is determined by the last x signs of E(t_K) and the first y signs of F(t_{K+1}) for some x + y = κ − 1 and by its place. (If W starts in the tag, it contains all of φ(t_K), as there are at most 2m − 1 essential letters of the tag in the stretch. The same holds on the other side.) So it occurs for two values of K.
- *Windows.* For x = 1, …, κ − 1 let W_x be the word that begins and ends with an essential letter and contains exactly the last x essential letters of t_K M_2 φ(t_K) and the first κ − x ones of ψ(t_{K+1}) M_1 t_{K+1}. As 1 ≤ x ≤ κ − 1, W_x lies in the stretch. X_K has only κ − 1 essential letters. So W_x contains a letter of exactly one tag (if x ≤ 2m − 1, only of t_{K+1}, otherwise only of t_K), and with it one complete marker. So its place is known, and by (2) it is unique. Without its first or its last letter it has κ − 1 essential letters and is repeated. So W_x is a MUS. It has κ − 1 = 2(2m − 1) distances between neighbouring essential letters, half of them 1 and half of them 2, and 6 letters of the marker. So |W_x| = 1 + 3(2m − 1) + 6 = 6m + 4 for all x.
- *The middle.* Let p be the middle letter of the triple number m of X_K. Its neighbours are the last bit of φ(t_K) and the first bit of ψ(t_{K+1}). So all κ − 1 words W_x contain p. A unique word that contains p and no complete tag has at least κ essential letters. So it contains a complete marker, and it has at least 6m + 4 letters. (A word with letters of both tags is longer than this.) If it contains a complete tag, it has at least 3m + 6 + (3m − 1) = 6m + 5 letters. So λ(p) = 6m + 4, and all W_x are used.
- *Tags.* For K ≠ 1 the word M_1 t_K is unique. So λ ≤ 3m + 6 on the tags.

**Counting.** Take the N − 2 stretches with 2 ≤ K ≤ N − 1. In each there are κ − 1 = 4m − 2 used MUSs. Between the tag and p the height changes at least 6m + 4 − (3m + 6) = 3m − 2 times, and on the other side too. By Lemma 1,

P(T) ≥ (N − 2)(4m − 2 + 6m − 4) = (N − 2)(10m − 6).

This proves (B). ∎

The bound is weak for small m, as the markers cost much. The program finds P(T) = 74006 for m = 3 and n = 73749. So this word is already a counterexample.

## 5. All large n, and more letters

Take a word T from Section 3 or 4. Let b be its block length (with the markers), and h the length of the windows, so h ≤ b and b = O(log n). Let a be a letter such that T has no run of 2b letters a: a digit in ψ in Section 3, or the letter 1 in Section 4. Let z be a word of σ − 6 or σ − 3 new different letters, each once. (For σ > 6 use the word with 6 letters. For σ = 4, 5 use the word with 3 letters.) Let T′ = z T a^r with r ≥ 0.

*In T we lose little.* A repeated word of T stays repeated. A unique word of T with at most h letters stays unique, unless it occurs also with letters of the end a^r. Then it is s a^i with i ≥ 1 and an end s of T, and |s| + i ≤ h. There are at most h² such words. Each has one place in T, and it touches at most two blocks. Take the stretches between two tags that are not touched, together with the tags and markers at their ends, and that do not contain one of the first h letters of T. There the counting of Section 3 or 4 is still right. It uses only words with at most h letters, and no word with at most h letters reaches from such a stretch to a letter of z or of the end a^r. So we lose O(h²) stretches with O(b) SUSs each. This is O((log n)³).

*In a^r we gain almost r.* Let c be the position of the last letter of T that is not a, and let p be the position number i in a^r with 2b < i < r. A unique word that contains p either lies in the last run of letters a, and then it is the complete run, or it contains c. The complete run has at least p − c + 1 letters, as i < r. The word from c to p is unique, as such a long run after another letter occurs only here. So λ(p) = p − c + 1. These heights are all different. So λ changes at least r − 2b − 2 times.

Together, P(T′) is at least the bound of (A) or (B) plus r − O((log n)³).

*Proof of (B′).* For σ ≥ 6 the lengths in (A) with β = 2 are 3v(4^v + 1). The quotient of neighbouring ones tends to 4. So for given n take the longest T with |z| + |T| ≤ n and fill up with letters a. Then |T| ≥ n/(4 + o(1)), and P(T′) ≥ n + |T|/3 − o(n) ≥ n(1 + 1/12 − o(1)). For σ = 3, 4, 5 the quotient is 16, and P(T′) ≥ n(1 + 1/144 − o(1)). ∎

## 6. Two letters

Here the method of Sections 3 and 4 gives nothing, because a letter shows only one digit. We use de Bruijn words. Take all words of k letters 0, 1. For x = x_1 … x_k let

R(x) = x_2 … x_k x_1, D(x) = x_2 … x_k x̄_1,

where the bar exchanges 0 and 1. These are the two words that can follow x when we move a window of length k by one letter. The *arrows* x → R(x) and x → D(x) correspond to the 2^{k+1} words of length k + 1. R and D are permutations. So the arrows of each kind form cycles. We take all of them, but leave out some R-cycles, and join the rest to one closed walk. Words on the cycles that were left out are visited only once. They become MUSs of length k, and we take care that they are far from each other.

**Arcs.** An *arc* is a set of cyclically consecutive indices among 1, …, k. The empty set and the full set are arcs too. There are at most k² arcs. Let 1_I be the word that is 1 exactly on I, and ⊕ the addition modulo 2 in each place. Then for 0 ≤ j ≤ k

(3) D^j(x) = R^j(x ⊕ 1_{[1,j]}), and for 0 ≤ j < k, D^{k+j}(x) = R^j(x ⊕ 1_{[j+1,k]}).

In particular D^k(x) = x̄. So two words on the same D-cycle are the same up to rotation and an arc.

**Good words.** A word z is *good* if

- (a) z has no cyclic run of k/5 or more equal letters;
- (b) there are no arcs I, I′ and no s with 1 ≤ s ≤ k − 1 and z ⊕ 1_I = R^s(z ⊕ 1_{I′}).

Rotations of good words are good. At most 2k·2^{k−k/5} words violate (a). For given s, I, I′ the words with z ⊕ R^s(z) = 1_I ⊕ R^s(1_{I′}) are at most 2^{k/2}, as z ⊕ z′ = R^s(z ⊕ z′) for two of them. So at most k⁵·2^{k/2} words violate (b). Hence almost all words are good. The *class* of z is its R-cycle. For good z it has k words, by (b) with empty arcs.

**The classes that we leave out.** Let 𝒮 be a set of classes of good words, as large as possible, such that for two different classes Z, Z′ in 𝒮 and z ∈ Z, no word z ⊕ 1_I ⊕ 1_{I′} is in Z′. For one z there are at most k⁴ such words. One z for each class is enough, because a rotation of an arc is an arc. So each class excludes at most k⁴ classes, itself included, and

(4) |𝒮| ≥ (1 − o(1)) 2^k/k⁵.

Let V be the set of all words in the classes of 𝒮. So |V| = k|𝒮|.

*Fact 1. If z ∈ V, then the words D^j(z) with 0 < j < 2k are not in V and are different from z.* Suppose that D^j(z) is in V. By (3) its class contains z ⊕ 1_I with an arc I that is not empty. By the choice of 𝒮 it is the class of z. So z ⊕ 1_I = R^s(z) for some s. As I is not empty, s is not 0 modulo k. This contradicts (b).

So the D-cycle of z has 2k different words, and z is the only one in V. Call these D-cycles *marked*.

*Fact 2. Let N be an R-cycle that is not in 𝒮 and that does not consist of the complements of a class in 𝒮. Let u be in N. Among the indices i = 0, …, k − 1 there are at most two for which R^i(u) lies on a marked D-cycle.* Let R^i(u) lie on the marked D-cycle of a word of the class Z. By (3), Z contains u ⊕ 1_J, where the arc J begins with the index i + 1 or ends with the index i (cyclically). J is not empty, as N ≠ Z, and not full, as N is not the class of the complements. Let i′, J′, Z′ be another such choice. With z = u ⊕ 1_J the word z ⊕ 1_J ⊕ 1_{J′} is in Z′. So Z′ = Z, and u ⊕ 1_{J′} = R^s(z) for some s. Now u = z ⊕ 1_J and also u = R^s(z) ⊕ 1_{J′} = R^s(z ⊕ 1_{J″}) with another arc J″. By (b), s is 0 modulo k, and J = J′. So there is only one arc J. It has one beginning and one end. This gives at most two indices.

**Joining the cycles.** We keep all D-cycles and all R-cycles that are not in 𝒮. Every word outside V lies on one D-cycle and on one kept R-cycle. If these belong to different closed walks, the two walks can be joined at this word. For every Z ∈ 𝒮 choose one word z_0 ∈ Z. We join only at *switches*. These are

- all words on D-cycles that are not marked;
- the words z̄ = D^k(z) with z ∈ V;
- the words D^{k+1}(z_0), one for each Z ∈ 𝒮.

*Fact 3. For large k all kept cycles can be joined to one closed walk at switches.* We show that every kept cycle is connected with the R-cycle of the word 1^k through switches.

*First,* let N be a kept R-cycle that is not the class of the complements of a class in 𝒮. Let u ∈ N, and let u have g zeros, g ≥ 1. We look for a word x in N that begins with 0 and lies on a D-cycle that is not marked. If g ≥ 3, there is one by Fact 2. If g ≤ 2, no word x in N lies on a marked D-cycle. Otherwise x ⊕ 1_J is good for an arc J. But the at most 2 zeros of x and the at most 2 ends of J cut the circle into at most 4 runs of equal letters, and one of them has at least (k − 2)/4 ≥ k/5 letters, for k ≥ 10. This contradicts (a). So we have x. The words x and D(x) lie on the same D-cycle and are switches. D(x) has one zero less. It is not in V, and its complement is not in V either, because the D-cycle is not marked. So the R-cycle of D(x) is of the same kind as N. After g such steps we are at 1^k.

*Second,* a D-cycle that is not marked contains only switches. The R-cycle of each of its words is kept, and as before it is of the kind of the first case.

*Third,* the marked D-cycle of z is connected at z̄ with the R-cycle of the complements of the class Z of z. This R-cycle is kept by Fact 1. The marked D-cycle of z_0 also contains the switch D^{k+1}(z_0), which is not in V. Its complement is D(z_0), which is not in V either. So its R-cycle is of the kind of the first case. So everything is connected.

Now take a set of switches, as small as possible, that connects all kept cycles. Join at them one after the other. The result is one closed walk that uses every arrow once, except the arrows x → R(x) with x ∈ V. At all other words, the walk stays on its R-cycle or on its D-cycle.

*Fact 4. Between two visits of the walk to V there are at least k + 1 steps.* The walk leaves z ∈ V with the arrow to D(z). The words D(z), …, D^{k−1}(z) are not switches. So the walk goes on along the D-cycle at least to D^k(z) = z̄. By Fact 1 none of these k words is in V.

**The word.** The walk uses the arrow 0^k → 0^k, as 0^k is not good. Start with this arrow. Let T be 0^k followed by the last letters of all words that are visited. Let A = |V| = k|𝒮|. The walk has 2^{k+1} − A arrows, so

n = 2^{k+1} − A + k.

T begins with 0^{k+1} and ends with 10^k (the letter before the last zeros is 1, since 0^{k+1} occurs only once). We have:

- all words of length k + 1 in T are unique;
- all words of length k − 1 are repeated: y is the end of the words 0y and 1y, and both are visited;
- of the words of length k, exactly those in V are unique. The others are visited twice by the closed walk.

So λ = k on the positions covered by the A words of V, and λ = k + 1 on all others. By Fact 4 these words do not overlap, and there is at least one position between two neighbours. The first and the last k/5 positions are not covered, by (a). So λ changes exactly 2A times. The used MUSs are the A words of V, and the words of length k + 1 that contain no word of V. As the words of V are at least k + 1 apart, exactly 2A of the n − k words of length k + 1 contain one. Each of the others contains a position that is not covered, and it is used. Altogether

(5) P(T) = A + (n − k − 2A) + 2A = n − k + A = 2^{k+1}, that is P(T) = n + k(|𝒮| − 1).

**All lengths.** Let r ≥ 1 and T′ = T 0^r. The new words of length at most k + 1 consist of zeros only. So all words of length k + 1 with a letter 1 stay unique, and so do the words of V. Each of the positions 2, …, n lies in a word of length k + 1 of T that has a letter 1. So their heights do not change. The used MUSs of T also stay, except 0^{k+1}. For 1 ≤ i ≤ r − 1 the height at n + i is k + 1 + i. Indeed, the word from the last letter 1 to n + i has this length and is unique. A shorter unique word would consist of zeros. It would be the complete last run, with k + r letters. This is not shorter. So λ changes at r − 1 more places, and P(T′) ≥ P(T) + r − 2.

*Proof of (C).* For given n choose k with 2^{k+1} + k ≤ n < 2^{k+2} + k + 1. The word T above has at most 2^{k+1} + k letters. Fill up with zeros. By (4) and (5), p_2(n) ≥ n + k(|𝒮| − 1) − 2 ≥ n + (1 − o(1)) 2^k/k⁴. As 2^k ≥ (1 − o(1)) n/4 and k ≤ log n, this proves (C) with every c < 1/4. ∎

## 7. Upper bounds

**Lemma 2.** Let n ≥ 1. The sum of the lengths of all MUSs of T is at most (n + 1) log(n + 1).

*Proof.* Let N = n + 1. Write T$ on a circle, where $ is a new letter. Let H_j be the entropy (in bits) of j consecutive letters that start at a random position of the circle. As there are N positions, H_j ≤ log N. For j ≥ 0,

(6) H_{j+1} − H_j = (1/N) Σ_w |O(w)| Ent(w).

Here w runs through the words of length j on the circle, O(w) is the set of the positions right after an occurrence of w, and Ent(w) is the entropy of the letter at a random position in O(w).

Fix j and w. Let Q be the set of the last positions r of MUSs T[l..r] with length at least j + 1 for which w is the word of length j before r. For r ∈ Q let w_r = T[l..r−1]. It ends with w, so r ∈ O(w_r) ⊆ O(w). For a letter c let Q_c be the set of the r ∈ Q at which the letter is c. The sets O(w_r) with r ∈ Q_c are disjoint. Indeed, if O(w_r) and O(w_{r′}) have a common position, one of the two words is an end of the other, say w_r of w_{r′}. Then r and r′ are both in O(w_r), and both have the letter c. But w_r c is unique. So r = r′. Moreover, O(w_r) contains a position with another letter than c, because w_r is repeated and w_r c is unique. (If the MUS has length 1, then w_r is the empty word, and O(w_r) contains the position of $.) So if c occurs n_c times in O(w), then |Q_c| ≤ min(n_c, |O(w)| − n_c).

Put q_c = n_c/|O(w)|. We claim Σ_c min(q_c, 1 − q_c) ≤ Ent(w). If all q_c ≤ 1/2, the left side is 1, and Ent(w) = Σ q_c log(1/q_c) ≥ 1. If one q_c is 1 − t with t < 1/2, the left side is 2t, and Ent(w) is at least the entropy of the law (t, 1 − t), which is at least 2t for t ≤ 1/2, as this entropy is concave. So |Q| ≤ |O(w)| Ent(w).

Different MUSs end at different positions. Sum over w and use (6): the number of the MUSs with length at least j + 1 is at most N(H_{j+1} − H_j). Sum over j = 0, …, n − 1. On the left side we get the sum of the lengths, and on the right side N·H_n ≤ N log N. ∎

**Plateaus.** Cut the positions 1, …, n into longest intervals [a, b] on which λ is constant. We call them plateaus. For a plateau with height ℓ let F = b − a, and let M be the number of the used MUSs of length ℓ that contain one of its positions. Each used MUS is counted once: on a unique word of length ℓ all heights are at most ℓ. So if a MUS of length ℓ contained positions of two plateaus of height ℓ, there would be a smaller height between them. Take a lowest plateau between them. A SUS for one of its positions would be a proper part of the MUS. This is impossible. By Lemma 1, and as c(T) = n − 1 − ΣF,

(7) P(T) = n − 1 + Σ (M − F),

where the sum is over all plateaus.

Outside of 1, …, n we put λ = ∞. So the first and the last plateau have a higher neighbour at the outer side. A plateau is a *valley* if both neighbours are higher, a *peak* if both are lower, and otherwise a *slope*.

*Claim.* M ≤ F + 2 − ℓ for a valley, M ≤ F for a slope, M ≤ F + ℓ − 2 for a peak.

*Proof.* Let I be a MUS of length ℓ that contains a position of [a, b]. If λ(a − 1) > ℓ, then I does not contain a − 1. So I starts at a or later. Let λ(a − 1) < ℓ. Then the SUS for a − 1 is T[a−ℓ+1..a−1], as in the proof of Lemma 1. I does not contain it. As I reaches a and has length ℓ, it starts at a − ℓ + 2 or later. In the same way I ends at b or earlier if λ(b + 1) > ℓ, and at b + ℓ − 2 or earlier if λ(b + 1) < ℓ. So the number of possible starts is at most b − a + 2 − ℓ for a valley, b − a for a slope, and b − a + ℓ − 2 for a peak. ∎

In a valley of height ℓ, every SUS for one of its positions lies inside the valley and is a MUS. So the valley has at least ℓ positions, and different valleys contain different MUSs, and so different words. As T has σ letters,

(8) the number of the valleys of height at most t is at most σ + … + σ^{⌊t⌋} ≤ 2σ^t.

**The inequalities.** Let v_0, h_1, v_1, h_2, …, h_q, v_q be the heights of the valleys and peaks from left to right. Let M_i, F_i belong to the peak h_i, and put g_i = M_i − F_i + 2 − v_i. By the claim, g_i ≤ h_i − v_i. By (7),

(9) P(T) ≤ n − 1 + (2 − v_0) + Σ_{i≥1} g_i ≤ n + Σ_{g_i > 0} g_i.

From now on we use only the i with g_i > 0. Put y_i = v_i + g_i. So y_i ≤ h_i and y_i ≥ 2, and the peak number i has M_i ≥ y_i − 2 used MUSs of length h_i ≥ y_i. Let N = n + 1 and L = log N. By Lemma 2,

(10) Σ (y_i − 2) y_i ≤ N L.

Count positions. A valley has at least v_i positions. A peak has at least one position. Between a valley and a peak there are at least h − v − 1 positions. So n ≥ Σ_{i=0}^{q} v_i + Σ_{i=1}^{q} (2h_i − v_{i−1} − v_i − 1) = v_q + Σ_{i=1}^{q} (2h_i − v_i − 1). All these terms are positive. With h_i ≥ v_i + g_i,

(11) Σ (y_i + g_i − 1) ≤ n.

Each term in (11) is at least 2. So there are at most n/2 indices, Σ y_i ≤ 3n/2, and by (10), Σ y_i² ≤ NL + 3N ≤ 2NL for L ≥ 3.

**Low valleys do not matter.** Let a = (L − 2 log L)/log σ. By (8) at most 2σ^a = 2N/L² valleys have v_i ≤ a. By the inequality of Cauchy and Schwarz, these i contribute at most Σ y_i ≤ (2N/L² · 2NL)^{1/2} = 2N/√L = o(n) to the sum in (9).

**The other ones.** Now v_i > a, so g_i < y_i − a. By (11) there are at most n/(a − 1) = o(n) such i. By (10) and (11), Σ y_i² ≤ (1 + o(1)) nL and Σ (y_i + g_i) ≤ (1 + o(1)) n.

*Two letters.* Here a = (1 − o(1))L. We have g_i ≤ y_i − a ≤ y_i²/(4a), as (y_i − 2a)² ≥ 0. So Σ g_i ≤ (1 + o(1)) nL/(4L) = (1/4 + o(1)) n.

*At least three letters.* Let u = a/L. Then u → 1/log σ < 3/4 for n → ∞. (For σ = 3 this is 0.631.) Let w = √(1 − u), so w > 1/2, and

α = (1 − w)/(2w(1 + w)), γ = 1 − 1/(2w), α + γ = w/(1 + w).

Then 0 ≤ γ < 1 and α ≥ 0, and for all real Y

αY² + γ(2Y − u) − (Y − u) = α(Y − 1 − w)² ≥ 0.

With Y = y_i/L this gives, after multiplication with L, y_i − a ≤ αy_i²/L + γ(2y_i − a). So (1 − γ)(y_i − a) ≤ αy_i²/L + γy_i. As g_i ≤ y_i − a and 1 − γ > 0, also (1 − γ)g_i ≤ αy_i²/L + γy_i, that is

g_i ≤ αy_i²/L + γ(y_i + g_i).

The sum over all i gives Σ g_i ≤ (α + γ + o(1)) n = (w/(1 + w) + o(1)) n. With (9) this proves (D). ∎

## 8. Open points

- For two letters we do not know whether p_2(n) − n grows in proportion to n. The bounds are n + c·n/(log n)⁴ and (5/4 + o(1))n. We did not try to get the best power of log n.
- For large alphabets put w as in (D). With β = log σ the lower bound of (A) has the form 1 + w²/(1 + w²), but it needs a few more letters than 2^β. The upper bound is 1 + w/(1 + w). We do not know the true factor for any σ ≥ 3.
- Lemma 2 looks at all MUSs. It is possible that a closer look at the positions without a MUS improves (D).
