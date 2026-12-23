import Target
import BlockCertificateSmall
import FastRows
import RootReduction

namespace TableCertificate

def partialTerm (i : ℕ) : ℕ := ((List.range i).map fastGap).sum

def fastTerm (i : ℕ) : ℕ := partialTerm (i+1)

theorem partial_succ (i : ℕ) : partialTerm (i+1) = partialTerm i + fastGap i := by
  unfold partialTerm
  rw [List.range_succ,List.map_append,List.sum_append]
  simp

theorem term_succ (i : ℕ) : fastTerm i = partialTerm (i+1) := rfl

def gapsAgree (idx prev : ℕ) : List ℕ → Bool
  | [] => true
  | m::ms => (prev < 10*m) && (prev + fastGap idx == 10*m) && gapsAgree (idx+1) (10*m) ms

theorem gapsAgree_sound {idx prev : ℕ} {ms : List ℕ}
    (check : gapsAgree idx prev ms = true) (hprev : partialTerm idx=prev) :
    (partialTerm (idx+ms.length) = ((ms.map (10*·)).getLast?).getD prev) ∧
      (∀ j, j<ms.length → fastTerm (idx+j) = 10*ms[j]!) ∧
      (∀ j, j<ms.length → 0 < fastGap (idx+j)) := by
  induction ms generalizing idx prev with
  | nil => simp [hprev]
  | cons m ms ih =>
    simp only [gapsAgree,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at check
    have next : partialTerm (idx+1)=10*m := by rw [partial_succ,hprev,check.1.2]
    obtain ⟨last,values,pos⟩ := ih check.2 next
    constructor
    · rw [show idx+(m::ms).length=idx+1+ms.length by simp; omega,last]
      cases ms <;> rfl
    · constructor
      · intro j hj
        cases j with
        | zero => simpa [term_succ] using next
        | succ j =>
          have hlt : j < ms.length := by simpa using hj
          simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using values j hlt
      · intro j hj
        cases j with
        | zero => simp only [Nat.add_zero]; omega
        | succ j =>
          have hlt : j < ms.length := by simpa using hj
          simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using pos j hlt

theorem included_bounds {cs : List ℕ} {start m : ℕ} (h : m ∈ included start cs) :
    start ≤ m ∧ m < start+cs.length := by
  induction cs generalizing start with
  | nil => simp [included] at h
  | cons c cs ih =>
    simp only [included] at h
    split at h
    next =>
      rcases List.mem_cons.mp h with rfl|mem
      · simp
      · obtain ⟨a,b⟩ := ih mem
        simp; omega
    next =>
      obtain ⟨a,b⟩ := ih h
      simp; omega

def Window (start stop idx outIdx prev last : ℕ) : Prop :=
  partialTerm idx = prev →
    partialTerm outIdx = last ∧
    (∀ m : ℕ, start ≤ m → m < stop → isPair m → ∃ i : ℕ, idx ≤ i ∧ i < outIdx ∧ fastTerm i = 10*m) ∧
    (∀ i : ℕ, idx ≤ i → i < outIdx → ∃ m : ℕ, start ≤ m ∧ m < stop ∧ isPair m ∧ fastTerm i = 10*m) ∧
    (∀ i : ℕ, idx ≤ i → i < outIdx → 0 < fastGap i)

theorem makeWindow {start idx prev : ℕ} {cs : List ℕ} {ps : List (Cert×Cert)}
    (exc : checkExcluded start cs=true)
    (pos : checkPairs (included start cs) ps=true)
    (agrees : gapsAgree idx prev (included start cs)=true) :
    Window start (start+cs.length) idx (idx+(included start cs).length) prev
      ((((included start cs).map (10*·)).getLast?).getD prev) := by
  intro hprev
  obtain ⟨last,seq,pf⟩ := gapsAgree_sound agrees hprev
  refine ⟨last,?_,?_,?_⟩
  · intro m hstart hstop hp
    have mem := checkExcluded_sound exc hstart hstop hp
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp mem
    have he : (included start cs)[j]! = m := by
      rw [getElem!_pos (included start cs) j hj]
      exact eq
    exact ⟨idx+j,by omega,by omega,by rw [seq j hj,he]⟩
  · intro i hstart hstop
    let j := i-idx
    have hj : j < (included start cs).length := by dsimp [j]; omega
    let m := (included start cs)[j]
    have mem : m ∈ included start cs := List.getElem_mem hj
    obtain ⟨lo,hi⟩ := included_bounds mem
    refine ⟨m,lo,hi,checkPairs_sound pos mem,?_⟩
    have eq : idx+j=i := by dsimp [j]; omega
    rw [← eq,seq j hj,getElem!_pos (included start cs) j hj]

  · intro i lo hi
    have h : i-idx < (included start cs).length := by omega
    have eq : idx+(i-idx)=i := by omega
    simpa only [eq] using pf (i-idx) h

theorem makeFixedWindow {start stop idx outIdx prev last : ℕ} {cs : List ℕ} {ps : List (Cert×Cert)}
    (exc : checkExcluded start cs=true)
    (pos : checkPairs (included start cs) ps=true)
    (agrees : gapsAgree idx prev (included start cs)=true)
    (hlen : start+cs.length=stop)
    (hcount : idx+(included start cs).length=outIdx)
    (hlast : (((included start cs).map (10*·)).getLast?).getD prev=last)
    (_ : outIdx ≤ 10000) : Window start stop idx outIdx prev last := by
  have h := makeWindow exc pos agrees
  rw [hlen,hcount,hlast] at h
  exact h

theorem joinWindow {a b c i j k u v w : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hij : i≤j) (hjk : j≤k)
    (left : Window a b i j u v) (right : Window b c j k v w) :
    Window a c i k u w := by
  intro h
  obtain ⟨m,h1,h2,hp⟩ := left h
  obtain ⟨e,h3,h4,hq⟩ := right m
  refine ⟨e,?_,?_,?_⟩
  · intro x ha hc px
    by_cases hx : x<b
    · obtain ⟨t,ti,tj,ht⟩ := h1 x ha hx px
      exact ⟨t,ti,by omega,ht⟩
    · obtain ⟨t,tj,tk,ht⟩ := h3 x (by omega) hc px
      exact ⟨t,by omega,tk,ht⟩
  · intro x hi hk
    by_cases hx : x<j
    · obtain ⟨m,ma,mb,pr,eq⟩ := h2 x hi hx
      exact ⟨m,ma,by omega,pr,eq⟩
    · obtain ⟨m,mb,mc,pr,eq⟩ := h4 x (by omega) hk
      exact ⟨m,by omega,mc,pr,eq⟩

  · intro x hi hk
    by_cases q : x<j
    · exact hp x hi q
    · exact hq x (by omega) hk

end TableCertificate
