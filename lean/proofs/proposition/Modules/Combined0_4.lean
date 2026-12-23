import CertGroup032
import CertGroup033
import CertGroup034
import CertGroup035
import CertGroup036
import CertGroup037
import CertGroup038
import CertGroup039

open TableCertificate

theorem combined0_4LL : Window 196609 208897 3511 3699 1965950 2088410 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup32 windowGroup33
theorem combined0_4LR : Window 208897 221185 3699 3894 2088410 2211580 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup34 windowGroup35
theorem combined0_4L : Window 196609 221185 3511 3894 1965950 2211580 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_4LL combined0_4LR
theorem combined0_4RL : Window 221185 233473 3894 4085 2211580 2334290 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup36 windowGroup37
theorem combined0_4RR : Window 233473 245761 4085 4287 2334290 2457290 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup38 windowGroup39
theorem combined0_4R : Window 221185 245761 3894 4287 2211580 2457290 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_4RL combined0_4RR
theorem combined0_4 : Window 196609 245761 3511 4287 1965950 2457290 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_4L combined0_4R
