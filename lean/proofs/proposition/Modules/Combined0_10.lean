import CertGroup080
import CertGroup081
import CertGroup082
import CertGroup083
import CertGroup084
import CertGroup085
import CertGroup086
import CertGroup087

open TableCertificate

theorem combined0_10LL : Window 491521 503809 7614 7774 4915040 5037020 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup80 windowGroup81
theorem combined0_10LR : Window 503809 516097 7774 7936 5037020 5160550 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup82 windowGroup83
theorem combined0_10L : Window 491521 516097 7614 7936 4915040 5160550 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_10LL combined0_10LR
theorem combined0_10RL : Window 516097 528385 7936 8093 5160550 5283400 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup84 windowGroup85
theorem combined0_10RR : Window 528385 540673 8093 8267 5283400 5406310 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) windowGroup86 windowGroup87
theorem combined0_10R : Window 516097 540673 7936 8267 5160550 5406310 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_10RL combined0_10RR
theorem combined0_10 : Window 491521 540673 7614 8267 4915040 5406310 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined0_10L combined0_10R
