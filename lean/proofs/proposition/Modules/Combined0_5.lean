import CertGroup040
import CertGroup041
import CertGroup042
import CertGroup043
import CertGroup044
import CertGroup045
import CertGroup046
import CertGroup047

open TableCertificate

theorem combined0_5LL : Window 245761 258049 4287 4479 2457290 2580350 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup40 windowGroup41
theorem combined0_5LR : Window 258049 270337 4479 4642 2580350 2702710 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup42 windowGroup43
theorem combined0_5L : Window 245761 270337 4287 4642 2457290 2702710 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_5LL combined0_5LR
theorem combined0_5RL : Window 270337 282625 4642 4810 2702710 2822440 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup44 windowGroup45
theorem combined0_5RR : Window 282625 294913 4810 4981 2822440 2948530 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup46 windowGroup47
theorem combined0_5R : Window 270337 294913 4642 4981 2702710 2948530 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_5RL combined0_5RR
theorem combined0_5 : Window 245761 294913 4287 4981 2457290 2948530 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_5L combined0_5R
