import CertGroup072
import CertGroup073
import CertGroup074
import CertGroup075
import CertGroup076
import CertGroup077
import CertGroup078
import CertGroup079

open TableCertificate

theorem combined0_9LL : Window 442369 454657 6949 7106 4422250 4546360 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup72 windowGroup73
theorem combined0_9LR : Window 454657 466945 7106 7287 4546360 4668410 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup74 windowGroup75
theorem combined0_9L : Window 442369 466945 6949 7287 4422250 4668410 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_9LL combined0_9LR
theorem combined0_9RL : Window 466945 479233 7287 7448 4668410 4792120 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup76 windowGroup77
theorem combined0_9RR : Window 479233 491521 7448 7614 4792120 4915040 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup78 windowGroup79
theorem combined0_9R : Window 466945 491521 7287 7614 4668410 4915040 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_9RL combined0_9RR
theorem combined0_9 : Window 442369 491521 6949 7614 4422250 4915040 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_9L combined0_9R
