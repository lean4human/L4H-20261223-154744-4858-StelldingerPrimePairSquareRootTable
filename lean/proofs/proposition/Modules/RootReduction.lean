import Target
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

namespace SixRoot

def lower (u : ℕ) : ℕ := 50*u^2-3
def upper (u : ℕ) : ℕ := 50*u^2+3

theorem parameter_iff (k : ℕ) :
    sixRoot k ↔ k=4 ∨ ∃ u : ℕ, 0 < u ∧ k=10*u ∧ (lower u).Prime ∧ (upper u).Prime := by
  constructor
  · rintro ⟨p,hp,hp6,hk⟩
    by_cases small : p ≤ 5
    · have hp2 := hp.two_le
      interval_cases p
      · exact False.elim ((by decide : ¬ (2+6 : ℕ).Prime) hp6)
      · exact False.elim ((by decide : ¬ (3+6 : ℕ).Prime) hp6)
      · exact False.elim ((by decide : ¬ (4 : ℕ).Prime) hp)
      · left
        nlinarith
    · have p5 : ¬ 5 ∣ p := by
        intro d
        rcases hp.eq_one_or_self_of_dvd 5 d with h | h <;> omega
      have p65 : ¬ 5 ∣ p+6 := by
        intro d
        rcases hp6.eq_one_or_self_of_dvd 5 d with h | h <;> omega
      have kk : k^2 % 2 = 0 := by omega
      have hEven : k%2=0 := by
        rw [pow_two,Nat.mul_mod] at kk
        have bound := Nat.mod_lt k (by decide : 0<2)
        interval_cases e : k%2 <;> simp_all
      have data :
          ∀ a : Fin 5, ∀ b : Fin 5, a.val ≠ 0 → (a.val+6)%5 ≠ 0 →
            (b.val*b.val)%5 = (2*a.val+6)%5 → b.val=0 := by decide
      have ha : p%5 ≠ 0 := fun h => p5 (Nat.dvd_of_mod_eq_zero h)
      have ha6 : (p%5+6)%5 ≠ 0 := by
        intro h
        apply p65
        exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.add_mod] using h)
      have hb : ((k%5)*(k%5))%5=(2*(p%5)+6)%5 := by
        have e := congrArg (· % 5) hk
        have e' : k*k=2*p+6 := by simpa [pow_two, two_mul, Nat.add_assoc] using hk
        rw [← Nat.mul_mod,e']
        simp [Nat.add_mod, Nat.mul_mod]
      have h5 : k%5=0 := data ⟨p%5,Nat.mod_lt _ (by decide)⟩
        ⟨k%5,Nat.mod_lt _ (by decide)⟩ ha ha6 hb
      have h10 : 10 ∣ k := (show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mod_eq_zero hEven) (Nat.dvd_of_mod_eq_zero h5)
      obtain ⟨u,rfl⟩ := h10
      have hu : 0 < u := by
        by_contra! h
        have : u=0 := by omega
        simp [this] at hk
      have eq : p+3=50*u^2 := by nlinarith
      have hlo : lower u=p := by unfold lower; omega
      have hhi : upper u=p+6 := by unfold upper; omega
      exact Or.inr ⟨u,hu,rfl,hlo ▸ hp,hhi ▸ hp6⟩
  · rintro (rfl | ⟨u,hu,rfl,hl,hh⟩)
    · exact ⟨5,by decide,by decide,by decide⟩
    · have h50 : 3 ≤ 50*u^2 := by nlinarith [Nat.one_le_pow 2 u (by omega)]
      have he : lower u + 6 = upper u := by unfold lower upper; omega
      refine ⟨lower u,hl,he ▸ hh,?_⟩
      unfold lower
      have hsum : (50*u^2-3)+(50*u^2-3+6)=100*u^2 := by omega
      rw [hsum]
      ring

end SixRoot
