import Combined1_0
import Combined1_1

open TableCertificate

theorem combined2_0 : Window 1 677867 1 10000 4 6778660 :=
  joinWindow (by decide) (by decide) (by decide) (by decide) combined1_0 combined1_1
