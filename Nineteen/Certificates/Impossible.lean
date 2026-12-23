import Nineteen.Cells.Groups
import Nineteen.Certificates.Groups1
import Nineteen.Certificates.Groups2
import Nineteen.Certificates.Groups3
import Nineteen.Certificates.Groups4
import Nineteen.Certificates.Hard1
import Nineteen.Certificates.Hard2
import Nineteen.Certificates.Hard3
import Nineteen.Certificates.Hard4
import Nineteen.Certificates.Hard5
import Nineteen.Certificates.Hard6
import Nineteen.Certificates.Hard7
import Nineteen.Certificates.Hard8
import Nineteen.Certificates.Hard9
import Nineteen.Certificates.Hard10
import Nineteen.Certificates.Hard11
import Nineteen.Certificates.Hard12
import Nineteen.Certificates.Hard13
import Nineteen.Certificates.Hard14
import Nineteen.Certificates.Hard15
/-- **No packing of nineteen squares has squares in all cells of one of the groups.** -/
theorem impossible {n : ℕ} : ∀ g ∈ Impossible.groups, cells.Impossible n g :=
  have : Impossible.groups = (Groups1 ++ Groups2 ++ Groups3 ++ Groups4 ++ [
  hard16710641, hard16710648, hard16710642, hard16710644, hard15663089, hard15663096, hard16709593, hard13565945, hard15661049, hard3667439, hard16709083,
  hard16708091, hard14612987, hard14613497, hard16708601, hard15661021, hard13565917, hard16775921, hard16775928]).map Excluded.g := by decide +kernel
  this ▸ Excluded.impossible _
