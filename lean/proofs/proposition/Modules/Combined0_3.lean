import CertGroup024
import CertGroup025
import CertGroup026
import CertGroup027
import CertGroup028
import CertGroup029
import CertGroup030
import CertGroup031

open TableCertificate

theorem combined0_3LL : Window 147457 159745 2754 2938 1473110 1596530 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup24 windowGroup25
theorem combined0_3LR : Window 159745 172033 2938 3122 1596530 1720310 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup26 windowGroup27
theorem combined0_3L : Window 147457 172033 2754 3122 1473110 1720310 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_3LL combined0_3LR
theorem combined0_3RL : Window 172033 184321 3122 3313 1720310 1842740 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup28 windowGroup29
theorem combined0_3RR : Window 184321 196609 3313 3511 1842740 1965950 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup30 windowGroup31
theorem combined0_3R : Window 172033 196609 3122 3511 1720310 1965950 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_3RL combined0_3RR
theorem combined0_3 : Window 147457 196609 2754 3511 1473110 1965950 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_3L combined0_3R
