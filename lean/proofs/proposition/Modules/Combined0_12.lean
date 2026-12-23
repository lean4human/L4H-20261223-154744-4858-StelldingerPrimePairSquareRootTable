import CertGroup096
import CertGroup097
import CertGroup098
import CertGroup099
import CertGroup100
import CertGroup101
import CertGroup102
import CertGroup103

open TableCertificate

theorem combined0_12LL : Window 589825 602113 8904 9058 5896870 6021040 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup96 windowGroup97
theorem combined0_12LR : Window 602113 614401 9058 9220 6021040 6143140 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup98 windowGroup99
theorem combined0_12L : Window 589825 614401 8904 9220 5896870 6143140 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_12LL combined0_12LR
theorem combined0_12RL : Window 614401 626689 9220 9369 6143140 6266650 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup100 windowGroup101
theorem combined0_12RR : Window 626689 638977 9369 9526 6266650 6389180 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup102 windowGroup103
theorem combined0_12R : Window 614401 638977 9220 9526 6143140 6389180 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_12RL combined0_12RR
theorem combined0_12 : Window 589825 638977 8904 9526 5896870 6389180 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_12L combined0_12R
