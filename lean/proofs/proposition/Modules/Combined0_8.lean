import CertGroup064
import CertGroup065
import CertGroup066
import CertGroup067
import CertGroup068
import CertGroup069
import CertGroup070
import CertGroup071

open TableCertificate

theorem combined0_8LL : Window 393217 405505 6312 6469 3931610 4053530 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup64 windowGroup65
theorem combined0_8LR : Window 405505 417793 6469 6638 4053530 4177780 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup66 windowGroup67
theorem combined0_8L : Window 393217 417793 6312 6638 3931610 4177780 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_8LL combined0_8LR
theorem combined0_8RL : Window 417793 430081 6638 6789 4177780 4299890 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup68 windowGroup69
theorem combined0_8RR : Window 430081 442369 6789 6949 4299890 4422250 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup70 windowGroup71
theorem combined0_8R : Window 417793 442369 6638 6949 4177780 4422250 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_8RL combined0_8RR
theorem combined0_8 : Window 393217 442369 6312 6949 3931610 4422250 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_8L combined0_8R
