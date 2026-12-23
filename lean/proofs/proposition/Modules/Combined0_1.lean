import CertGroup008
import CertGroup009
import CertGroup010
import CertGroup011
import CertGroup012
import CertGroup013
import CertGroup014
import CertGroup015

open TableCertificate

theorem combined0_1LL : Window 49153 61441 1090 1315 490360 612490 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup8 windowGroup9
theorem combined0_1LR : Window 61441 73729 1315 1538 612490 737210 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup10 windowGroup11
theorem combined0_1L : Window 49153 73729 1090 1538 490360 737210 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_1LL combined0_1LR
theorem combined0_1RL : Window 73729 86017 1538 1749 737210 859570 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup12 windowGroup13
theorem combined0_1RR : Window 86017 98305 1749 1956 859570 980920 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup14 windowGroup15
theorem combined0_1R : Window 73729 98305 1538 1956 737210 980920 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_1RL combined0_1RR
theorem combined0_1 : Window 49153 98305 1090 1956 490360 980920 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_1L combined0_1R
