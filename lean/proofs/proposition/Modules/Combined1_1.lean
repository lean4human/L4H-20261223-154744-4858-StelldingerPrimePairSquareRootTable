import Combined0_8
import Combined0_9
import Combined0_10
import Combined0_11
import Combined0_12
import Combined0_13

open TableCertificate

theorem combined1_1LR : Window 442369 540673 6949 8267 4422250 5406310 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_9 combined0_10
theorem combined1_1L : Window 393217 540673 6312 8267 3931610 5406310 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_8 combined1_1LR
theorem combined1_1RR : Window 589825 677867 8904 10000 5896870 6778660 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_12 combined0_13
theorem combined1_1R : Window 540673 677867 8267 10000 5406310 6778660 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_11 combined1_1RR
theorem combined1_1 : Window 393217 677867 6312 10000 3931610 6778660 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined1_1L combined1_1R
