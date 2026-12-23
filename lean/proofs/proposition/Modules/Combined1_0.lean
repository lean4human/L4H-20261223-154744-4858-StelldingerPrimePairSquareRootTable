import Combined0_0
import Combined0_1
import Combined0_2
import Combined0_3
import Combined0_4
import Combined0_5
import Combined0_6
import Combined0_7

open TableCertificate

theorem combined1_0LL : Window 1 98305 1 1956 4 980920 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_0 combined0_1
theorem combined1_0LR : Window 98305 196609 1956 3511 980920 1965950 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_2 combined0_3
theorem combined1_0L : Window 1 196609 1 3511 4 1965950 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined1_0LL combined1_0LR
theorem combined1_0RL : Window 196609 294913 3511 4981 1965950 2948530 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_4 combined0_5
theorem combined1_0RR : Window 294913 393217 4981 6312 2948530 3931610 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_6 combined0_7
theorem combined1_0R : Window 196609 393217 3511 6312 1965950 3931610 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined1_0RL combined1_0RR
theorem combined1_0 : Window 1 393217 1 6312 4 3931610 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined1_0L combined1_0R
