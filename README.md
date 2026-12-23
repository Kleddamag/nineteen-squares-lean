# Nineteen unit squares

**Theorem.** The smallest square that holds nineteen unit squares, turned as you like and without overlap, has the side 3 + 4√2/3 = 4.88561808…, the
side of the packing that Robert Wainwright found in 1979.

This folder is a complete proof in Lean 4. `Nineteen/Statement.lean` says exactly what is claimed, in 27 lines, and needs only the definitions of a
unit square and of a packing. `Nineteen/OwnStatement.lean` says it once more in everyday terms (a square is any image of [0, s] × [0, s] under a map
that keeps all distances) and proves that both mean the same. The last lines of `Nineteen.lean` make the build fail if anything else is proved, or if
a proof uses more than Lean's three standard axioms. The proof has 62 Lean files with 3,141 lines, and 131 certificates with 16 MB.

It is not the first proof of this theorem (see Credits). What is new, as far as we know, is that Lean's kernel checks every step, so that no other
program has to be trusted.

## Check it yourself

You need Lean's installer [elan](https://lean-lang.org/install), about 11 GB of disk (Lean 3 GB, Mathlib 7 GB) and, once, the internet for the
compiled Mathlib.

    lake exe cache get && lake build

On an Apple M4 Pro, Lean needs about 870 seconds of processor time for our files, 5 minutes with 4 processes. One process needs at most 4.8 GB, and
part of that is Mathlib files that all processes share. With little memory: `LEAN_NUM_THREADS=2 lake build`.

`./check.sh` first compares every file with its checksum in `files.txt`. Then it does the same from scratch, with as many processes as your memory and
processor allow (fewer: `LEAN_NUM_THREADS=2 ./check.sh`), and lets Lean's second program, `leanchecker`, read every compiled file of this folder
again.

## What you have to trust

- That `Nineteen/Statement.lean` or `Nineteen/OwnStatement.lean` says what you mean by the theorem. Please read one of them.
- Lean's kernel with its arithmetic for large numbers, and the axioms `propext`, `Classical.choice` and `Quot.sound`.
- The compiled Mathlib that `lake exe cache get` downloads. If you don't want to trust it, leave this command out (`NO_CACHE=1 ./check.sh`): Lean then
  compiles Mathlib itself, which takes hours.

You need not trust the certificates, nor the programs that searched for them; these programs are not in this folder, because the proof doesn't need
them. No step relies on Lean's compiler (no `native_decide`), and there is no `sorry`. `leanchecker` uses the same kernel as Lean, so it is a second
look, not an independent one.

## How the proof goes

1. **The packing exists** (`Wainwright/`). Eleven squares stand upright, eight are turned by 45 degrees. All their coordinates have the
   form (a + b√2)/6 with whole numbers a and b, so Lean tests the packing exactly.
2. **Cells** (`Cells/`). Take a packing in a box of side at most 4.88562, a hair more than the claimed side. Every centre lies in one of 24 cells, and
   two centres never share one. So five cells stay empty, which leaves 42,504 choices.
3. **Groups** (`Certificates/`). There are 196 groups of 9 to 19 cells each that can't all be occupied at once. Up to the eight symmetries of the box,
   every choice contains one of these groups, except five choices around Wainwright's packing.
4. **One kind of step** (`Checker/`) proves all this: a square cuts a triangle off the region where another one can still be. The certificates list
   about 700,000 such steps, Lean checks each of them, and `Checker/Sound.lean` proves that this is enough.
5. **Shared facts** (`Meaning/Facts.lean`). If two, three or four cells close together are occupied, their squares can't be everywhere in them. 621
   facts say where they can still be. Each is proved once, and every group that contains these cells starts from there. The 19 hardest groups need two
   to five stages, the later ones with finer angles. 13 groups are divided into cases for the angle of a square.
6. **Around the best packing** (`LastStep/Certificate.lean`, `LastStep/Five.lean`). In the five choices that remain, sixteen squares have the same
   cells, and three stand so close to a border that each may be in either of two cells. One certificate takes all five together and squeezes fifteen
   of the squares into small places and small ranges of angles.
7. **The last step** (`LastStep/Fifteen.lean`). These fifteen squares already need the full side, without a distinction of cases: if the side were any
   smaller, two of the turned squares, which are mirror images of each other in the best packing, would overlap.

`Nineteen.lean` lists all files in reading order. Those with mathematics in them start with a few sentences on what they do; the others only load
certificates, which the comments in `Checker/Load.lean`, `Checker/LoadFacts.lean` and `Checker/MakeGrid.lean` explain. `files.txt` gives lines, bytes
and SHA-256 of every file, so that a damaged or cut off one is noticed.

## State

Every statement here has been checked by Lean. The proof was built from scratch on 23 December 2026; `goal` depends only on `propext`,
`Classical.choice` and `Quot.sound`, and `leanchecker` accepted all files. Two checkers written independently of Lean's
kernel accepted `goal` with everything behind it, the parts of Mathlib it uses included: `nanoda` (34,472 declarations, 7 minutes, 7.4 GB) and
`con-leche` (32,923 by its way of counting, 74 minutes, 3 GB), after an export of about 40 minutes. They read the version of a few hours earlier; since
then only the commands that load the certificates have changed, and a comparison found every theorem, proof and number the same.

Not proved here: what all packings in a square of this side look like. There are many: some squares of Wainwright's can move, as Strydom's text
describes. There is no written version of the proof yet.

The proof, the programs and the texts were written by AI agents (Claude). No person has reviewed the proof yet.

## Credits

- **Robert Wainwright** found the packing in 1979. Erich Friedman's survey *Packing Unit Squares in Squares* (Electronic Journal of Combinatorics,
  Dynamic Survey DS7) made it known.
- **Oscar Fitzharding** published the first proof that we know of on 16 October 2026 ([sq19](https://github.com/ofitzharding/sq19), [issue
  640](https://github.com/jlevy/squares/issues/640)). It is in Lean and trusts Lean's compiler for 4,320 facts. Strydom's proof follows its outline,
  as that text says: cells that hold one square, patterns of occupied cells, squares captured around the best packing, chains of contacts at the end.
  So it stands behind ours too. The form of our basic definitions comes from Fitzharding's proof for seventeen squares,
  [sq17-lean](https://github.com/ofitzharding/sq17-lean).
- **Migael Strydom** published a much shorter proof on 19 December 2026 ([s19-square-packing](https://github.com/migaelstrydom/s19-square-packing),
  [issue 1329](https://github.com/jlevy/squares/issues/1329)), with a checker in C and interval arithmetic; it, too, was written by AI agents
  (Claude). It showed us that this way works for nineteen and where the hard part lies. From there we have:
  - *The coordinates of the packing.* They and the order of its squares come from the table in `PROOF.md`, section 1 (only square 15 stands
    elsewhere). What we changed is in `LICENSES.md`.
  - *The contacts of the last step.* `PROOF.md`, section 6.2, adds up three chains of contacts. Two of them are in `LastStep/Fifteen.lean`, too: from
    the left wall along the squares 1, 2, 14, 13, and from the right upper corner along 10, 11, 13, in its numbers. Our fifteen squares are its eight,
    their mirror images, and square 4.

  Our own in the last step: instead of the third chain, the lowest corner of square 13 can't lie inside the block of 4, 5, 7 and 8. The packing and
  its mirror image are used together, so that no case is left, and one angle remains where there were eight. Before we chose our own 24 cells, we
  tried our method on Strydom's 25 cells, classes and pieces, only to measure. The cells, the groups, the shared facts and all certificates are our
  own.
- **DrTorkal** published the short proof for seventeen squares ([issue 1253](https://github.com/jlevy/squares/issues/1253)) from which our method
  comes: excluded groups of cells, and regions of centres for ranges of angles.
- The **Squares Project** of jlevy ([jlevy/squares](https://github.com/jlevy/squares)) collected and reviewed these proofs.
- The checker comes from [our proof for seventeen squares](https://github.com/Kleddamag/seventeen-squares-lean), whose README has further credits.
- **Lean** and **Mathlib** by their communities.

The licences are in `LICENSES.md`.
