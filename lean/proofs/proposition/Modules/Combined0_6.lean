import CertGroup048
import CertGroup049
import CertGroup050
import CertGroup051
import CertGroup052
import CertGroup053
import CertGroup054
import CertGroup055

open TableCertificate

theorem combined0_6LL : Window 294913 307201 4981 5146 2948530 3071810 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup48 windowGroup49
theorem combined0_6LR : Window 307201 319489 5146 5307 3071810 3194810 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup50 windowGroup51
theorem combined0_6L : Window 294913 319489 4981 5307 2948530 3194810 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_6LL combined0_6LR
theorem combined0_6RL : Window 319489 331777 5307 5474 3194810 3317170 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup52 windowGroup53
theorem combined0_6RR : Window 331777 344065 5474 5655 3317170 3440020 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup54 windowGroup55
theorem combined0_6R : Window 319489 344065 5307 5655 3194810 3440020 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_6RL combined0_6RR
theorem combined0_6 : Window 294913 344065 4981 5655 2948530 3440020 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_6L combined0_6R
