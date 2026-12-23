import Target
import Mathlib.Tactic.IntervalCases

namespace TableCertificate

def fieldValue (cs : List Char) : ℕ := cs.foldl (fun s c => 32 * s +
    (if c.toNat ≤ 90 then c.toNat - 65 else c.toNat - 71)) 0

def rowValues : List Char → List ℕ
  | a::b::c::cs => fieldValue [a,b,c] :: rowValues cs
  | _ => []

theorem rowValues_field {cs : List Char} {j : ℕ} (hj : 3*(j+1) ≤ cs.length) :
    (rowValues cs)[j]! = fieldValue ((cs.drop (3*j)).take 3) := by
  induction j generalizing cs with
  | zero =>
    rcases cs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
      simp only [List.length_nil, List.length_cons] at hj <;> try omega
    rfl
  | succ j ih =>
    rcases cs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
      simp only [List.length_nil, List.length_cons] at hj <;> try omega
    have ht : 3*(j+1) ≤ rest.length := by omega
    rw [show 3*(j+1) = 3+3*j by omega, ← List.drop_drop]
    change (rowValues rest)[j]! = fieldValue ((rest.drop (3*j)).take 3)
    exact ih ht

def rowMatches (r : ℕ) (data : List ℕ) : Prop :=
  let cs := ((sixRows[r]?).getD "").toList
  cs.length = 300 ∧ rowValues cs = data

instance (r : ℕ) (data : List ℕ) : Decidable (rowMatches r data) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem rowMatches_gap {r j : ℕ} {data : List ℕ} (h : rowMatches r data) (hj : j < 100) :
    sixGap (100*r+j) = data[j]! := by
  have hr : (100*r+j)/100 = r := by omega
  have hmod : (100*r+j)%100 = j := by omega
  rw [sixGap,hr,hmod]
  change fieldValue ((((sixRows[r]?).getD "").toList.drop (3*j)).take 3) = data[j]!
  have eq := rowValues_field (cs := ((sixRows[r]?).getD "").toList) (j:=j) (by rw [h.1]; omega)
  rw [← eq,h.2]

end TableCertificate
