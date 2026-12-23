import CertGroup104
import CertGroup105
import CertGroup106
import CertGroup107
import CertGroup108
import CertGroup109
import CertGroup110

open TableCertificate

theorem combined0_13LR : Window 645121 657409 9605 9753 6450610 6573280 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup105 windowGroup106
theorem combined0_13L : Window 638977 657409 9526 9753 6389180 6573280 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup104 combined0_13LR
theorem combined0_13RL : Window 657409 669697 9753 9907 6573280 6696520 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup107 windowGroup108
theorem combined0_13RR : Window 669697 677867 9907 10000 6696520 6778660 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup109 windowGroup110
theorem combined0_13R : Window 657409 677867 9753 10000 6573280 6778660 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_13RL combined0_13RR
theorem combined0_13 : Window 638977 677867 9526 10000 6389180 6778660 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_13L combined0_13R
