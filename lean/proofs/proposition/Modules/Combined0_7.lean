import CertGroup056
import CertGroup057
import CertGroup058
import CertGroup059
import CertGroup060
import CertGroup061
import CertGroup062
import CertGroup063

open TableCertificate

theorem combined0_7LL : Window 344065 356353 5655 5813 3440020 3563320 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup56 windowGroup57
theorem combined0_7LR : Window 356353 368641 5813 5983 3563320 3685820 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup58 windowGroup59
theorem combined0_7L : Window 344065 368641 5655 5983 3440020 3685820 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_7LL combined0_7LR
theorem combined0_7RL : Window 368641 380929 5983 6141 3685820 3809080 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup60 windowGroup61
theorem combined0_7RR : Window 380929 393217 6141 6312 3809080 3931610 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup62 windowGroup63
theorem combined0_7R : Window 368641 393217 5983 6312 3685820 3931610 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_7RL combined0_7RR
theorem combined0_7 : Window 344065 393217 5655 6312 3440020 3931610 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_7L combined0_7R
