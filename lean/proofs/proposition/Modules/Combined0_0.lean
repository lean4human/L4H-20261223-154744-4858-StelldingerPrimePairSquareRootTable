import CertGroup000
import CertGroup001
import CertGroup002
import CertGroup003
import CertGroup004
import CertGroup005
import CertGroup006
import CertGroup007

open TableCertificate

theorem combined0_0LL : Window 1 12289 1 375 4 122540 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup0 windowGroup1
theorem combined0_0LR : Window 12289 24577 375 648 122540 245210 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup2 windowGroup3
theorem combined0_0L : Window 1 24577 1 648 4 245210 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_0LL combined0_0LR
theorem combined0_0RL : Window 24577 36865 648 880 245210 367840 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup4 windowGroup5
theorem combined0_0RR : Window 36865 49153 880 1090 367840 490360 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup6 windowGroup7
theorem combined0_0R : Window 24577 49153 648 1090 245210 490360 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_0RL combined0_0RR
theorem combined0_0 : Window 1 49153 1 1090 4 490360 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_0L combined0_0R
