import Nineteen.Checker.MakeGrid
import Nineteen.Certificates.CellPlaces
/-! The classes around the best packing. Three of its squares stand beside a border: one in the cells 1 or 9, its mirror image in 2 or 10, and a loose one in
11 or 21. The other sixteen have a cell for sure. So one place for each of the three, joined from two cells, takes all five classes together. -/

/-- where the squares are at the start -/
def FiveStart : Nat → Place | 1 => places 1 ++ places 9 | 2 => places 2 ++ places 10 | 11 => places 11 ++ places 21 | c => places c

/-! 130 angle ranges, narrow only around 0 and 90 degrees and where the square in the middle has its smallest and largest angle -/
angle_grid FiveGrid "
  0/1 1/301 1/157 1/90 1/64 1/46 1/36 1/28 1/23 1/19 3/49 2/27 2/23 4/41 1/9 1/8 4/29 2/13 3/17 1/5 7/31 1/4 5/19 10/37 13/47 12/43 20/71 25/88 37/129
  24/83 7/24 5/17 27/91 29/97 19/63 7/23 23/75 17/55 24/77 11/35 19/60 15/47 19/59 12/37 17/52 28/85 143/428 23/68 13/38 17/49 20/57 16/45 23/64 4/11
  7/19 19/51 23/61 29/76 22/57 16/41 15/38 59/148 23/57 20/49 33/80 29/70 47/113 29/69 17/40 46/107 23/53 18/41 35/79 30/67 19/42 16/35 6/13 7/15 33/70
  29/61 25/52 16/33 24/49 44/89 284/569 56/111 35/69 25/49 20/39 16/31 41/79 12/23 32/61 19/36 26/49 8/15 22/41 34/63 32/59 6/11 17/31 43/78 46/83
  34/61 37/66 31/55 17/30 23/40 7/12 3/5 12/19 2/3 7/10 11/15 22/29 7/9 4/5 23/28 16/19 19/22 23/26 9/10 11/12 27/29 35/37 23/24 32/33 45/46 78/79
  150/151 1/1"
regions FiveStart FiveGrid FiveStart "data/Five.start"
