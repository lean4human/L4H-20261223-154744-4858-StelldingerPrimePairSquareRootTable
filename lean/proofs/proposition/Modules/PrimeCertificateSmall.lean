import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.List.Prime

namespace TableCertificate

private theorem prime_dvd_prod {q : ℕ} (hq : q.Prime) (fs : List ℕ)
    (h : q ∣ fs.prod) (hprime : ∀ r ∈ fs, r.Prime) : q ∈ fs := by
  induction fs with
  | nil => simp [List.prod_nil, hq.not_dvd_one] at h
  | cons r rs ih =>
    rw [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with hr | ht
    · have eq := (hprime r List.mem_cons_self).eq_one_or_self_of_dvd q hr
      rcases eq with eq | eq
      · exact False.elim (hq.ne_one eq)
      · exact List.mem_cons.mpr (Or.inl eq)
    · exact List.mem_cons_of_mem _ (ih ht (fun r hr => hprime r (List.mem_cons_of_mem _ hr)))

theorem lucas_cert {n a : ℕ} {fs : List ℕ}
    (h : 1 < n) (prod : fs.prod = n-1)
    (prime : ∀ p ∈ fs, p.Prime)
    (one : Nat.powMod a (n-1) n = 1)
    (nonone : ∀ p ∈ fs, Nat.powMod a ((n-1)/p) n ≠ 1) : n.Prime := by
  apply lucas_primality n (a:ZMod n)
  · have hm : (a^(n-1) : ℕ) % n = 1 := (Nat.powMod_def ..) ▸ one
    rw [← Nat.cast_pow, ← ZMod.natCast_mod]
    rw [hm]; norm_num
  · intro q hq hd
    have mem := prime_dvd_prod hq fs (prod ▸ hd) prime
    intro eq
    apply nonone q mem
    rw [Nat.powMod_def]
    have hmod : (a^((n-1)/q) : ZMod n) = 1 := by simpa using eq
    have hn : NeZero n := ⟨by omega⟩
    have : Fact (1 < n) := ⟨h⟩
    have hv := congrArg ZMod.val hmod
    rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one] at hv
    exact hv

inductive Cert where
  | t : Cert
  | s (p : ℕ) : Cert
  | n (p a : ℕ) (factors : List Cert) : Cert

def value : Cert → ℕ
  | .t => 2
  | .s p => p
  | .n p _ _ => p

def validFuel : ℕ → Cert → Bool
  | 0, _ => false
  | _+1, .t => true
  | _+1, .s p => decide (p ≤ 17) && decide p.Prime
  | fuel+1, .n p a factors =>
    let vs := factors.map value
    decide (1 < p ∧ vs.prod = p-1 ∧ Nat.powMod a (p-1) p = 1) &&
      vs.all (fun q => Nat.powMod a ((p-1)/q) p != 1) &&
      factors.all (validFuel fuel)

theorem validFuel_prime (fuel : ℕ) (c : Cert) (hc : validFuel fuel c = true) :
    (value c).Prime := by
  induction fuel generalizing c with
  | zero => simp [validFuel] at hc
  | succ fuel ih =>
    cases c with
    | t => decide
    | s p =>
      simp only [validFuel, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact hc.2
    | n p a fs =>
      simp only [validFuel, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at hc
      obtain ⟨⟨⟨hp,prod,one⟩,nonone⟩,sub⟩ := hc
      apply lucas_cert (n:=p) (a:=a) (fs:=fs.map value) hp prod _ one nonone
      intro q hq
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hq
      exact ih d (sub d hd)

end TableCertificate
