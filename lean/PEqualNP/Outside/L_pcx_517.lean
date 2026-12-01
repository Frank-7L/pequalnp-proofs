import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_517_aux

structure GD (k : ℕ) (Y : Type) (A : (Fin k → Y) → Prop) where
  ι : Type
  fin : Fintype ι
  R : ι → Fin k → Y → Prop
  hR : ∀ y, A y ↔ ∃ t, ∀ j, R t j (y j)
  e : ι → Fin k → Y
  he : ∀ t, A (e t)
  sep : ∀ t t', t ≠ t' → ∃ S : Finset (Fin k),
    ¬ A (fun j => if j ∈ S then e t' j else e t j)

instance GD.instFintype {k : ℕ} {Y : Type} {A : (Fin k → Y) → Prop} (D : GD k Y A) :
    Fintype D.ι := D.fin

def GD.congr {k : ℕ} {Y : Type} {A A' : (Fin k → Y) → Prop} (D : GD k Y A)
    (h : ∀ y, A y ↔ A' y) : GD k Y A' where
  ι := D.ι
  fin := D.fin
  R := D.R
  hR y := (h y).symm.trans (D.hR y)
  e := D.e
  he t := (h _).1 (D.he t)
  sep t t' hne := by
    obtain ⟨S, hS⟩ := D.sep t t' hne
    exact ⟨S, fun h' => hS ((h _).2 h')⟩

theorem main {k g : ℕ} (hk : 0 < k) {Y : Fin g → Type} {A : ∀ i, (Fin k → Y i) → Prop}
    (D : ∀ i, GD k (Y i) (A i)) (s : ℕ) :
    (∃ P : Fin s → Fin k → (∀ i, Y i) → Prop, ∀ x : Fin k → ∀ i, Y i,
      (∀ i, A i (fun j => x j i)) ↔ ∃ h, ∀ j, P h j (x j)) ↔
      Finset.univ.prod (fun i => Fintype.card (D i).ι) ≤ s := by
  classical
  constructor
  · rintro ⟨P, hP⟩
    let E : (∀ i, (D i).ι) → Fin k → ∀ i, Y i := fun t j i => (D i).e (t i) j
    have hE : ∀ t, ∃ h, ∀ j, P h j (E t j) := fun t => (hP (E t)).1 (fun i => (D i).he (t i))
    choose H hH using hE
    have hinj : Function.Injective H := by
      intro t t' htt
      by_contra hne
      obtain ⟨i, hi⟩ : ∃ i, t i ≠ t' i := by
        by_contra hc; push Not at hc; exact hne (funext hc)
      obtain ⟨S, hS⟩ := (D i).sep _ _ hi
      let z : Fin k → ∀ i, Y i := fun j => if j ∈ S then E t' j else E t j
      have hz : ∃ h, ∀ j, P h j (z j) := ⟨H t, fun j => by
        simp only [z]; split_ifs
        · rw [htt]; exact hH t' j
        · exact hH t j⟩
      have := ((hP z).2 hz) i
      apply hS
      convert this using 2 with j
      simp only [z]; split_ifs <;> rfl
    have := Fintype.card_le_of_injective H hinj
    simpa [Fintype.card_pi] using this
  · intro hle
    let T := ∀ i, (D i).ι
    let eq := Fintype.equivFin T
    have hcard : Fintype.card T ≤ s := by simpa [T, Fintype.card_pi] using hle
    refine ⟨fun h j y => ∃ t : T, (eq t).val = h.val ∧ ∀ i, (D i).R (t i) j (y i), ?_⟩
    intro x
    constructor
    · intro hx
      have : ∀ i, ∃ ti, ∀ j, (D i).R ti j (x j i) := fun i => ((D i).hR _).1 (hx i)
      choose t ht using this
      exact ⟨⟨(eq t).val, lt_of_lt_of_le (eq t).isLt hcard⟩, fun j => ⟨t, rfl, fun i => ht i j⟩⟩
    · rintro ⟨h, hh⟩
      obtain ⟨t0, ht0, -⟩ := hh ⟨0, hk⟩
      intro i
      refine ((D i).hR _).2 ⟨t0 i, fun j => ?_⟩
      obtain ⟨t, ht, hR⟩ := hh j
      have : t = t0 := eq.injective (Fin.ext (ht.trans ht0.symm))
      subst this
      exact hR i

def Af {k r c : ℕ} (y : Fin k → Finset (Fin r × Fin c)) : Prop :=
  ∀ u : Fin r, ∀ v : Fin c, ∃ j, (u, v) ∈ y j

def Ap {k r c : ℕ} (y : Fin k → Finset (Fin r × Fin c)) : Prop :=
  ∃ u : Fin r, ∀ v : Fin c, ∃ j, (u, v) ∈ y j

def fullD (k r c : ℕ) : GD k (Finset (Fin r × Fin c)) Af where
  ι := Fin r × Fin c → Fin k
  fin := inferInstance
  R f j y := ∀ p, f p = j → p ∈ y
  hR y := by
    constructor
    · intro h
      choose f hf using h
      exact ⟨fun p => f p.1 p.2, fun j p hp => by subst hp; exact hf p.1 p.2⟩
    · rintro ⟨f, hf⟩ u v
      exact ⟨f (u, v), hf _ _ rfl⟩
  e f j := Finset.univ.filter (fun p => f p = j)
  he f u v := ⟨f (u, v), by simp⟩
  sep f f' hne := by
    obtain ⟨p, hp⟩ : ∃ p, f p ≠ f' p := by
      by_contra hc; push Not at hc; exact hne (funext hc)
    refine ⟨{f p}, fun h => ?_⟩
    obtain ⟨j, hj⟩ := h p.1 p.2
    by_cases hjp : j = f p
    · subst hjp; simp at hj; exact hp hj.symm
    · simp [hjp] at hj; exact hjp hj.symm

abbrev NCf (k c : ℕ) := {f : Fin c → Fin k // ¬ ∀ v w, f v = f w}

def pR {k r c : ℕ} : (Fin r × NCf k c ⊕ Fin k) → Fin k → Finset (Fin r × Fin c) → Prop
  | Sum.inl (u, f), j, y => ∀ v, f.1 v = j → (u, v) ∈ y
  | Sum.inr j0, j, y => j = j0 → ∃ u, ∀ v, (u, v) ∈ y

def pe {k r c : ℕ} (hr : 0 < r) : (Fin r × NCf k c ⊕ Fin k) → Fin k → Finset (Fin r × Fin c)
  | Sum.inl (u, f), j => Finset.univ.filter (fun p => p.1 = u ∧ f.1 p.2 = j)
  | Sum.inr j0, j => Finset.univ.filter (fun p => p.1 = ⟨0, hr⟩ ∧ j = j0)

theorem nc_ex {k c : ℕ} (f : NCf k c) (j0 : Fin k) : ∃ v, f.1 v ≠ j0 := by
  by_contra h
  push Not at h
  exact f.2 (fun v w => (h v).trans (h w).symm)

def partD (k r c : ℕ) (hr : 0 < r) (hc : 0 < c) : GD k (Finset (Fin r × Fin c)) Ap where
  ι := Fin r × NCf k c ⊕ Fin k
  fin := inferInstance
  R := pR
  hR y := by
    constructor
    · rintro ⟨u, hu⟩
      choose f hf using hu
      by_cases hcst : ∀ v w, f v = f w
      · refine ⟨Sum.inr (f ⟨0, hc⟩), fun j => ?_⟩
        intro hj
        subst hj
        exact ⟨u, fun v => by rw [← hcst v]; exact hf v⟩
      · refine ⟨Sum.inl (u, ⟨f, hcst⟩), fun j => ?_⟩
        intro v hv
        subst hv
        exact hf v
    · rintro ⟨t, ht⟩
      rcases t with ⟨u, f⟩ | j0
      · exact ⟨u, fun v => ⟨f.1 v, ht (f.1 v) v rfl⟩⟩
      · obtain ⟨u, hu⟩ := ht j0 rfl
        exact ⟨u, fun v => ⟨j0, hu v⟩⟩
  e := pe hr
  he t := by
    rcases t with ⟨u, f⟩ | j0
    · exact ⟨u, fun v => ⟨f.1 v, by simp [pe]⟩⟩
    · exact ⟨⟨0, hr⟩, fun v => ⟨j0, by simp [pe]⟩⟩
  sep t t' hne := by
    rcases t with ⟨u, f⟩ | j0 <;> rcases t' with ⟨u', f'⟩ | j0'
    · by_cases huu : u = u'
      · subst huu
        have hff : f ≠ f' := by intro h; subst h; exact hne rfl
        obtain ⟨v, hv⟩ : ∃ v, f.1 v ≠ f'.1 v := by
          by_contra hc; push Not at hc; exact hff (Subtype.ext (funext hc))
        refine ⟨{f.1 v}, ?_⟩
        rintro ⟨u'', hu''⟩
        obtain ⟨j, hj⟩ := hu'' v
        by_cases hjp : j = f.1 v
        · subst hjp; simp [pe] at hj; exact hv hj.2.symm
        · simp [pe, hjp] at hj; exact hjp hj.2.symm
      · refine ⟨{f.1 ⟨0, hc⟩}, ?_⟩
        rintro ⟨u'', hu''⟩
        by_cases hu : u'' = u
        · subst hu
          obtain ⟨j, hj⟩ := hu'' ⟨0, hc⟩
          by_cases hjp : j = f.1 ⟨0, hc⟩
          · subst hjp; simp [pe] at hj; exact huu hj.1
          · simp [pe, hjp] at hj; exact hjp hj.symm
        · obtain ⟨v', hv'⟩ := nc_ex f' (f.1 ⟨0, hc⟩)
          obtain ⟨j, hj⟩ := hu'' v'
          by_cases hjp : j = f.1 ⟨0, hc⟩
          · subst hjp; simp [pe] at hj; exact hv' hj.2
          · simp [pe, hjp] at hj; exact hu hj.1
    · refine ⟨Finset.univ.filter (fun j => j ≠ j0'), ?_⟩
      rintro ⟨u'', hu''⟩
      by_cases hu : u'' = u
      · subst hu
        obtain ⟨v, hv⟩ := nc_ex f j0'
        obtain ⟨j, hj⟩ := hu'' v
        by_cases hjp : j = j0'
        · subst hjp; simp [pe] at hj; exact hv hj
        · simp [pe, hjp] at hj
      · obtain ⟨j, hj⟩ := hu'' ⟨0, hc⟩
        by_cases hjp : j = j0'
        · subst hjp; simp [pe] at hj; exact hu hj.1
        · simp [pe, hjp] at hj
    · refine ⟨{j0}, ?_⟩
      rintro ⟨u'', hu''⟩
      by_cases hu : u'' = u'
      · subst hu
        obtain ⟨v, hv⟩ := nc_ex f' j0
        obtain ⟨j, hj⟩ := hu'' v
        by_cases hjp : j = j0
        · subst hjp; simp [pe] at hj; exact hv hj
        · simp [pe, hjp] at hj
      · obtain ⟨j, hj⟩ := hu'' ⟨0, hc⟩
        by_cases hjp : j = j0
        · subst hjp; simp [pe] at hj; exact hu hj.1
        · simp [pe, hjp] at hj
    · have hjj : j0 ≠ j0' := by intro h; subst h; exact hne rfl
      refine ⟨{j0}, ?_⟩
      rintro ⟨u'', hu''⟩
      obtain ⟨j, hj⟩ := hu'' ⟨0, hc⟩
      by_cases hjp : j = j0
      · subst hjp; simp [pe] at hj; exact hjj hj.2
      · simp [pe, hjp] at hj

theorem card_const (k c : ℕ) (hc : 0 < c) :
    Fintype.card {f : Fin c → Fin k // ∀ v w, f v = f w} = k := by
  let E : {f : Fin c → Fin k // ∀ v w, f v = f w} ≃ Fin k :=
    { toFun := fun f => f.1 ⟨0, hc⟩
      invFun := fun j => ⟨fun _ => j, fun _ _ => rfl⟩
      left_inv := fun f => Subtype.ext (funext fun v => f.2 ⟨0, hc⟩ v)
      right_inv := fun j => rfl }
  rw [Fintype.card_congr E]
  simp

theorem card_partD (k r c : ℕ) (hr : 0 < r) (hc : 0 < c) :
    Fintype.card (partD k r c hr hc).ι = r * (k ^ c - k) + k := by
  show Fintype.card (Fin r × NCf k c ⊕ Fin k) = _
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_subtype_compl, card_const k c hc]
  simp

theorem card_fullD (k r c : ℕ) :
    Fintype.card (fullD k r c).ι = k ^ (r * c) := by
  show Fintype.card (Fin r × Fin c → Fin k) = _
  simp

def mkD (k r c : ℕ) (hr : 0 < r) (hc : 0 < c) :
    (b : Bool) → GD k (Finset (Fin r × Fin c)) (fun y => if b = true then Af y else Ap y)
  | true => (fullD k r c).congr (fun y => by simp)
  | false => (partD k r c hr hc).congr (fun y => by simp)

theorem card_mkD (k r c : ℕ) (hr : 0 < r) (hc : 0 < c) (b : Bool) :
    Fintype.card (mkD k r c hr hc b).ι =
      if b = true then k ^ (r * c) else r * (k ^ c - k) + k := by
  cases b
  · exact card_partD k r c hr hc
  · exact card_fullD k r c

end PEqualNP.Outside.L_pcx_517_aux

open PEqualNP.Outside.L_pcx_517_aux

theorem PEqualNP.Outside.L_pcx_517 : (∀ (k g : Nat) (rows cols : Fin g → Nat) (full : Fin g → Bool),
  2 ≤ k → (∀ i, 0 < rows i ∧ 0 < cols i) →
  let X := (i : Fin g) → Finset (Fin (rows i) × Fin (cols i))
  let accepts := fun x : Fin k → X => ∀ i : Fin g,
    let denied := fun u : Fin (rows i) =>
      ∀ v : Fin (cols i), ∃ j : Fin k, (u, v) ∈ x j i
    if full i then ∀ u, denied u else ∃ u, denied u
  let Q := Finset.univ.prod (fun i : Fin g =>
    if full i then k ^ (rows i * cols i)
    else rows i * (k ^ cols i - k) + k)
  ∀ s : Nat,
    (∃ P : Fin s → Fin k → X → Prop, ∀ x, accepts x ↔ ∃ h, ∀ j, P h j (x j))
      ↔ Q ≤ s) := by
  intro k g rows cols full hk hpos X accepts Q s
  have h := main (k := k) (by omega) (Y := fun i => Finset (Fin (rows i) × Fin (cols i)))
    (A := fun i y => if full i = true then Af y else Ap y)
    (fun i => mkD k (rows i) (cols i) (hpos i).1 (hpos i).2 (full i)) s
  simp only [card_mkD] at h
  exact h
