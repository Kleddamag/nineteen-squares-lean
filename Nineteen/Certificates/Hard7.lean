import Nineteen.Certificates.Stages3
import Nineteen.Certificates.Grids1
import Nineteen.Certificates.Grids2
import Nineteen.Certificates.Grids3
import Nineteen.Certificates.Hard6
stage h16708601p1_2 GridC5 from (after (119, 120) 9 h16708601_1.places)
stage h16708601p1_3 GridC8 from h16708601p1_2.places
stage h16708601p1_4 GridC12 from h16708601p1_3.places
stage h16708601p1q0_5 GridC14 from (upto (1495, 1848) 0 h16708601p1_4.places)
stage h16708601p1q1_5 GridA1 from (after (1495, 1848) 0 h16708601p1_4.places)
def hard16708601 : Excluded := ⟨16708601, h16708601_1 (.cases (119, 120) 9 (h16708601p0_2 (h16708601p0_3 h16708601p0_4)) (h16708601p1_2 (h16708601p1_3 (h16708601p1_4
  (.cases (1495, 1848) 0 h16708601p1q0_5 h16708601p1q1_5)))))⟩
