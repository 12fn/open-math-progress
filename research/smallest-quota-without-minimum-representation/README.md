# Weighted voting: 12 is the smallest quota without a minimum representation

**In short.** Eight parties sit in a council. They have 7, 6, 6, 4, 4, 4, 3 and 2 votes. A motion passes if the parties that support it have at least 12 votes together. The number 12 is called the *quota*.

Other numbers can describe the same voting rule. If all votes and the quota are doubled, exactly the same groups of parties win. So one looks for the *smallest* numbers. **Is there always one best list of votes, in which every party has the smallest number that it can have at all?** Such a list is called a *minimum representation*.

The answer is no, and this council is a known example. In 2021 X. Molinero, M. Serna and M. Taberner-Ortiz asked for the smallest quota for which this can happen. They knew that it is more than 3 and at most 12.

**It is 12. Every voting rule that can be written with whole numbers and a quota of at most 11 has a minimum representation.** So the known example already has the smallest quota. For the quota 12 we also give the complete list of examples: they are all built on this one.

**An example you can check by hand.** The parties with 3 and 2 votes can exchange their votes, and still the same groups win. So each party can be given its smallest number in some list: 7, 6, 6, 4, 4, 4, 2, 2. But not all at once:

| group | votes 7, 6, 6, 4, 4, 4, **3, 2** | votes 7, 6, 6, 4, 4, 4, **2, 3** | votes 7, 6, 6, 4, 4, 4, **2, 2** |
|---|---|---|---|
| the 7 and the last two | 12, wins | 12, wins | **11** |
| the 7 and one 4 | 11, loses | 11, loses | **11** |
| three 4s | 12, wins | 12, wins | 12 |
| one 6 and the last two | 11, loses | 11, loses | 10 |
| two 4s and the seventh party | 11, loses | 10, loses | 10 |
| two 4s and the eighth party | 10, loses | 11, loses | 10 |

In the last column a group that must win and a group that must lose both have 11 votes. So no quota fits. A list with still smaller numbers does not exist either: each number in the last column is the smallest that this party can have in any list ([PROOF.md](PROOF.md), section 3).

> **Checking status (23 December 2026):** computer-assisted. That the example has no minimum representation is proved by hand, and so is the case of quotas up to 5. The quotas 6 to 11 rest on certificates that a short program checks with whole numbers in about a second. The notes behind this page were refereed once, by a separate AI session with a method and programs of its own. The verdict was "sound with fixes", and the fixes concerned only the wording. They are included. The page uses the method of that session, with its certificates, and its shorter hand proof for the example. Every step was worked through again when this page was written, the checker was written anew, and the table for quota 5 was made shorter. **The text of this page was then refereed once, by another separate AI session.** It read the whole proof and wrote its own checker for the certificates, which is not in this folder. That checker accepts all files and finds the same 54 open boxes. The verdict was "ready with fixes". One condition in PROOF.md, section 6 was worded wrongly, although the program tested the right one. The fixes are included, and nobody has refereed them again. Nothing is checked in Lean. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** we found no earlier answer. Some of the closest papers we could not read, and we had no list of papers that cite the source. GitHub issues were searched by topic on the same day, and nothing was found. See [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## The source

Xavier Molinero, Maria Serna and Marc Taberner-Ortiz, [*On Weights and Quotas for Weighted Majority Voting Games*](https://doi.org/10.3390/g12040091), Games 12 (2021), 91. In Section 7, on p. 18 of 25, they write (WMVG means weighted majority voting game):

> We have proved that, for a quota q ≤ 3, all minimum sum representations are minimum. However, the representation [12; 7, 6, 6, 4, 4, 4, 3, 2] given in [29] is a minimum sum representation, but it is not a minimum representation. It is interesting to find the smallest quota 3 < q < 12 such that there exists a WMVG without minimum representation.

Here [29] is a paper of J. Freixas and X. Molinero (2009). The definition is on p. 4:

> **Definition 1.** A representation $`[q;w_1,w_2,\dots,w_n]`$ of a WMVG Γ is said to be *minimum* if, for any representation $`[q';w'_1,w'_2,\dots,w'_n]`$ of Γ, we have that $`w_i\le w'_i`$, for i ∈ N.

All representations are in whole numbers. In a *minimum sum* representation the sum of the weights is as small as possible.

**Two readings, one answer.** A game has many representations with different quotas. The question does not say which quota is meant: that of any representation, or that of a minimum-sum representation, as in the sentence about q ≤ 3. Our result covers *every* representation with quota at most 11, and the example with quota 12 is a minimum-sum representation. So the answer is 12 in both readings, and there is no quota with 3 < q < 12 of the kind asked for.

**What stands.** Everything. The result for q ≤ 3 is right, and the example is right.

## What is proved

**(a) Quota at most 11.** Every weighted game that has a representation with quota at most 11 has a minimum representation, for any number of players.

**(b) Quota 12.** Weights above 12 count as 12, because such a player wins alone in any case. Players of weight 0 do not matter. A game [12; w] has no minimum representation exactly if the weights are

| weight | 2 | 3 | 4 | 6 | 7 | 8, 10, 11, 12 | 1, 5, 9 |
|---|---|---|---|---|---|---|---|
| number of players | 1 | 1 | 3 or more | 2 or more | 1 or more | any | none |

**(c)** The least number of players is 8, and only the known example has 8.

**(d) The same threshold for a unique minimum-sum representation.** A game with quota at most 11 has only one minimum-sum representation. The games in (b) have exactly two. The weights 2 and 3 change places in them.

The proofs are in [PROOF.md](PROOF.md).

## How the proof works

**The example, by hand.** Suppose that the same game is written with other numbers and quota Q. Let s be the sum of the two numbers that replace 3 and 2.

- 7 + 3 + 2 wins and 7 + 4 loses. So each number for a 4 is at most s − 1. Three 4s win, so Q ≤ 3(s − 1).
- 6 + 6 wins and 6 + 3 + 2 loses. So each number for a 6 is at least s + 1. As 6 + 3 + 2 loses, Q ≥ (s + 1) + s + 1 = 2(s + 1).

So 2(s + 1) ≤ 3(s − 1), and this gives s ≥ 5. But the players with 3 and 2 can change places. In a minimum representation both would have at most 2, and s would be at most 4. This is a contradiction.

**Small quotas.** In the other direction one compares a winning group with a losing group, again and again, until the bounds for the single players are reached. For quotas up to 5 this fits into short tables.

**Quotas 6 to 11, with the computer.** There are infinitely many games, because the number of players has no limit. But a bound that is proved for some players stays true if more players come in. So the games can be sorted into finitely many boxes ("at least two 6s, exactly one 5, …"), and in each box one list of numbers is the minimum for all games. For quota 11 there are 2,320 such boxes. For each number in the list there is a *certificate*: a few winning and losing groups with multipliers. Adding them up gives the bound. For quota 12 the same method settles everything except 54 boxes, and these are the list in (b).

## What is by hand, and what rests on the computer

| statement | by hand | certificates |
|---|---|---|
| the games in (b) have no minimum representation | yes | |
| exactly two minimum-sum representations, (d) | yes | |
| quotas 1 to 5 | yes, with tables | 2 to 5 again |
| quotas 6 to 11 | only the reasons why the certificates are enough | yes |
| the list in (b) is complete | only the reasons why the certificates are enough | yes |

**Three methods.** The result was computed in three ways:

1. *Boxes with certificates.* This is the method above, made by the session that refereed the notes, before it opened the programs of the notes. It is complete for the quotas 2 to 12.
2. *One exact linear program for each weight in each game*, after a lemma that limits the number of players. It is complete for the quotas 2 to 12. The run for quota 12 was finished only for this page, after the notes were refereed.
3. *Adding up exchange inequalities*, with the same lemma. It is complete for the quotas 2 to 12. For the quotas 10 and 12 it needs certificates from linear programming for some games.

The first method shares no program with the other two, and it does not use the lemma. But the methods are not independent in every way. Methods 1 and 2, and the certificates in method 3, use the same idea: linear programming, with an average over players of equal weight. Methods 2 and 3 were written by one session, so they are less independent of each other. All three use the easy step that leaves out weights of 0 and weights that win alone. All were written by Claude models. A reader who does not want to rely on any of them needs only the checker.

## What is not proved

- We have no short proof for the quotas 6 to 11.
- Two representations that differ only by an exchange of two players' weights count as different here, as in the paper. We did not study for which quota two minimum-sum representations can differ in more than that.
- **Equal weights for equivalent players.** One can allow only representations in which players who can change places have equal weights. The example then does have a smallest representation, [14; 8, 7, 7, 5, 5, 5, 3, 3] (Freixas and Kurz). For this notion one of our programs found that the smallest quota without a minimum is at least 16. This was computed by only one program and was not refereed. The program is not in this folder. By an example of Kurz with nine voters the value is at most 46.

## What was known, and by whom

- **Molinero, Serna and Taberner-Ortiz (2021):** the question, and the case q ≤ 3 (Lemma 2, p. 15).
- **The example.** The paper of 2021 takes it from J. Freixas and X. Molinero, *On the existence of a minimum integer representation for weighted voting systems*, Ann. Oper. Res. 166 (2009), 243–260, who list all 154 games with eight players without a minimum representation. Freixas and Kurz credit it to S. Muroga, T. Tsuboi and C. R. Baugh (1970), who also verified that all games with fewer than eight players have a minimum representation.
- **J. Freixas and S. Kurz,** [*On minimum integer representations of weighted games*](https://arxiv.org/abs/1103.0868), Math. Soc. Sci. 67 (2014), 9–22: a systematic study. They note that the 3 and the 2 in the example can be exchanged.
- **S. Kurz,** [*On minimum sum representations for weighted voting games*](https://arxiv.org/abs/1103.1445), Ann. Oper. Res. 196 (2012), 361–369: all games with nine voters. We read the arXiv version of May 2018. We have not read the printed correction, Ann. Oper. Res. 271 (2018), 1087–1089. This does not answer the question, because games with a small quota can have more players.
- Comparing winning and losing groups, and certificates from linear programming, are standard tools in this field.

## Check it yourself

```sh
sh check.sh        # about a second, needs Python 3.9
```

Set `PYTHON` to choose an interpreter.

- [check_certificates.py](check_certificates.py) is the program to read. It checks all certificates in [certificates](certificates) with whole numbers and the standard library, without linear programming ([check_certificates.out](check_certificates.out)). Why this is enough is in PROOF.md, section 6.
- [check_examples.py](check_examples.py) checks the parts that are done by hand: the example, all its representations with total at most 36, one game from each of the 54 boxes, and the tables for the quotas 2 to 5 ([check_examples.out](check_examples.out)).
- [other-programs](other-programs) has the program that found the certificates and the programs for methods 2 and 3, with their results. `check.sh` does not run them.

## Not checked

- **Not read:** the papers of Freixas and Molinero of 2009 and 2010, the paper of Muroga, Tsuboi and Baugh (1970), and J. R. Isbell, *On the enumeration of majority games* (1959). What is said about them here comes from the papers that cite them. An earlier remark on small quotas could be there.
- We had no list of papers that cite the paper of 2021.
- The question and Definition 1 were compared with the page images. The other quotations and references were compared with the text extracted from the PDF files.

## Use of AI

The notes, the programs, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Molinero, Serna and Taberner-Ortiz for the question.
