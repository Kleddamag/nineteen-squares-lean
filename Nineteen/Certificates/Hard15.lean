import Nineteen.Certificates.Stages3
import Nineteen.Certificates.Grids1
import Nineteen.Certificates.Grids2
import Nineteen.Certificates.Grids3
import Nineteen.Certificates.Hard14
stage h16775928p3_2 GridD15 from (upto (119, 120) 11 (after (209, 120) 11 (after (28085, 11628) 11 (after (221, 60) 11 h16775928_1.places))))
stage h16775928p4_2 GridA1 from (upto (240, 418) 11 (after (119, 120) 11 (after (209, 120) 11 (after (28085, 11628) 11 (after (221, 60) 11 h16775928_1.places)))))
stage h16775928p5_2 GridA1 from (upto (24640, 59502) 11 (after (240, 418) 11 (after (119, 120) 11 (after (209, 120) 11 (after (28085, 11628) 11 (after (221, 60) 11
  h16775928_1.places))))))
stage h16775928p5_3 GridD21 from h16775928p5_2.places
stage h16775928p6_2 GridD18 from (upto (69, 260) 11 (after (24640, 59502) 11 (after (240, 418) 11 (after (119, 120) 11 (after (209, 120) 11 (after (28085, 11628) 11
  (after (221, 60) 11 h16775928_1.places)))))))
stage h16775928p7_2 GridD15 from (after (69, 260) 11 (after (24640, 59502) 11 (after (240, 418) 11 (after (119, 120) 11 (after (209, 120) 11 (after (28085, 11628) 11
  (after (221, 60) 11 h16775928_1.places)))))))
def hard16775928 : Excluded := ⟨16775928, h16775928_1 (.cases (221, 60) 11 h16775928p0_2 (.cases (28085, 11628) 11 h16775928p1_2 (.cases (209, 120) 11 (h16775928p2_2
  h16775928p2_3) (.cases (119, 120) 11 h16775928p3_2 (.cases (240, 418) 11 h16775928p4_2 (.cases (24640, 59502) 11 (h16775928p5_2 h16775928p5_3) (.cases (69, 260) 11
  h16775928p6_2 h16775928p7_2)))))))⟩
