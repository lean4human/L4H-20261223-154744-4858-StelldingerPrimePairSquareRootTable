import CertGroup016
import CertGroup017
import CertGroup018
import CertGroup019
import CertGroup020
import CertGroup021
import CertGroup022
import CertGroup023

open TableCertificate

theorem combined0_2LL : Window 98305 110593 1956 2151 980920 1105090 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup16 windowGroup17
theorem combined0_2LR : Window 110593 122881 2151 2346 1105090 1228150 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup18 windowGroup19
theorem combined0_2L : Window 98305 122881 1956 2346 980920 1228150 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_2LL combined0_2LR
theorem combined0_2RL : Window 122881 135169 2346 2558 1228150 1350340 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup20 windowGroup21
theorem combined0_2RR : Window 135169 147457 2558 2754 1350340 1473110 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup22 windowGroup23
theorem combined0_2R : Window 122881 147457 2346 2754 1228150 1473110 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_2RL combined0_2RR
theorem combined0_2 : Window 98305 147457 1956 2754 980920 1473110 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_2L combined0_2R
