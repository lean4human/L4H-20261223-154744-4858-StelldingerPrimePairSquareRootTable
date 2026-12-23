import PrimeCertificateSmall

namespace TableCertificate

def lo (m : ℕ) : ℕ := 50*m^2-3
def hi (m : ℕ) : ℕ := 50*m^2+3

def isPair (m : ℕ) : Prop := (lo m).Prime ∧ (hi m).Prime

def baseDigit (c : Char) : ℕ :=
  if c.toNat ≤ 90 then c.toNat-65 else c.toNat-71

def decode : List Char → List ℕ
  | a::b::c::d::e::tail =>
    (baseDigit a*1048576+baseDigit b*32768+baseDigit c*1024+baseDigit d*32+baseDigit e)::decode tail
  | _ => []

def excluded (m code : ℕ) : Bool :=
  let q := code/2
  let v := if code%2=0 then lo m else hi m
  decide (1 < q ∧ q < v ∧ q ∣ v)

theorem excluded_sound {m code : ℕ} (h : excluded m code = true) : ¬ isPair m := by
  unfold excluded at h
  dsimp only at h
  split at h <;> simp only [decide_eq_true_eq] at h
  all_goals
    obtain ⟨h1,h2,hd⟩ := h
    intro hp
  · rcases hp.1.eq_one_or_self_of_dvd (code/2) hd with e|e <;> omega
  · rcases hp.2.eq_one_or_self_of_dvd (code/2) hd with e|e <;> omega

def checkExcluded (start : ℕ) : List ℕ → Bool
  | [] => true
  | c::cs => (c==0 || excluded start c) && checkExcluded (start+1) cs

def included (start : ℕ) : List ℕ → List ℕ
  | [] => []
  | c::cs => if c=0 then start::included (start+1) cs else included (start+1) cs

theorem checkExcluded_sound {cs : List ℕ} {start m : ℕ}
    (h : checkExcluded start cs = true) (hlo : start ≤ m) (hhi : m < start+cs.length)
    (hp : isPair m) : m ∈ included start cs := by
  induction cs generalizing start with
  | nil => simp at hhi; omega
  | cons c cs ih =>
    simp only [checkExcluded,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
    simp only [included]
    by_cases eq : m=start
    · subst m
      rcases h.1 with hz|hex
      · simp [hz]
      · exact False.elim (excluded_sound hex hp)
    · have next := ih h.2 (by omega) (by simp at hhi; omega)
      split
      · exact List.mem_cons_of_mem _ next
      · exact next

def checkPairs : List ℕ → List (Cert × Cert) → Bool
  | [], [] => true
  | m::ms, (l,h)::ps =>
     (value l == lo m) && (value h == hi m) &&
       validFuel 64 l && validFuel 64 h && checkPairs ms ps
  | _, _ => false

theorem checkPairs_sound {ms : List ℕ} {ps : List (Cert × Cert)}
    (ok : checkPairs ms ps = true) {m : ℕ} (mem : m ∈ ms) : isPair m := by
  induction ms generalizing ps with
  | nil => simp at mem
  | cons i ms ih =>
    cases ps with
    | nil => simp [checkPairs] at ok
    | cons p ps =>
      rcases p with ⟨l,h⟩
      simp only [checkPairs,Bool.and_eq_true,beq_iff_eq] at ok
      rcases List.mem_cons.mp mem with rfl|mt
      · exact ⟨ok.1.1.1.1 ▸ validFuel_prime 64 l ok.1.1.2,
           ok.1.1.1.2 ▸ validFuel_prime 64 h ok.1.2⟩
      · exact ih ok.2 mt

theorem block_sound {start m : ℕ} {codes : List ℕ} {ps : List (Cert×Cert)}
    (excludedOk : checkExcluded start codes=true)
    (pairOk : checkPairs (included start codes) ps=true)
    (hlo : start≤m) (hhi : m<start+codes.length) :
    isPair m ↔ m ∈ included start codes :=
  ⟨fun h => checkExcluded_sound excludedOk hlo hhi h, checkPairs_sound pairOk⟩

end TableCertificate
