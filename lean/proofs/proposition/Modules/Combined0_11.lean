import CertGroup088
import CertGroup089
import CertGroup090
import CertGroup091
import CertGroup092
import CertGroup093
import CertGroup094
import CertGroup095

open TableCertificate

theorem combined0_11LL : Window 540673 552961 8267 8432 5406310 5529230 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup88 windowGroup89
theorem combined0_11LR : Window 552961 565249 8432 8585 5529230 5651720 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup90 windowGroup91
theorem combined0_11L : Window 540673 565249 8267 8585 5406310 5651720 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_11LL combined0_11LR
theorem combined0_11RL : Window 565249 577537 8585 8753 5651720 5773330 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup92 windowGroup93
theorem combined0_11RR : Window 577537 589825 8753 8904 5773330 5896870 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup94 windowGroup95
theorem combined0_11R : Window 565249 589825 8585 8904 5651720 5896870 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_11RL combined0_11RR
theorem combined0_11 : Window 540673 589825 8267 8904 5406310 5896870 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_11L combined0_11R
