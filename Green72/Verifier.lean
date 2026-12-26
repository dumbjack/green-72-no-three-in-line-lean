/-
Copyright 2026 Hong Haomiao (dumbjack) and Gemini Neon.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

namespace Green72Verifier

/-! ### Pure-`ℕ` lexicographic and angular orders in the upper half-plane -/

/-- Strict `(y, x)` lexicographic order on `ℕ × ℕ`. -/
def lexLt (a b : ℕ × ℕ) : Bool :=
  (a.2 < b.2) || (a.2 == b.2 && a.1 < b.1)

lemma lexLt_iff (a b : ℕ × ℕ) :
    lexLt a b = true ↔ a.2 < b.2 ∨ (a.2 = b.2 ∧ a.1 < b.1) := by
  simp [lexLt]

lemma lexLt_trans {a b c : ℕ × ℕ} (h1 : lexLt a b = true) (h2 : lexLt b c = true) :
    lexLt a c = true := by
  rw [lexLt_iff] at h1 h2 ⊢
  omega

lemma lexLt_ne {a b : ℕ × ℕ} (h : lexLt a b = true) : a ≠ b := by
  rw [lexLt_iff] at h
  intro heq; subst heq; omega

/-- Strict angular order of rays `a → b` and `a → c` in the upper half-plane (`lexLt a b`, `lexLt a c`).
Equivalent in `ℤ` to `(b.1 - a.1) * (c.2 - a.2) > (c.1 - a.1) * (b.2 - a.2)`. -/
def angLt (a b c : ℕ × ℕ) : Prop :=
  c.1 * (b.2 - a.2) + a.1 * (c.2 - a.2) < b.1 * (c.2 - a.2) + a.1 * (b.2 - a.2)

/-- Cross product in `ℤ` of `(b - a)` and `(c - a)`. -/
def crossZ (a b c : ℕ × ℕ) : ℤ :=
  ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) -
  ((c.1 : ℤ) - (a.1 : ℤ)) * ((b.2 : ℤ) - (a.2 : ℤ))

lemma angLt_iff_crossZ_pos {a b c : ℕ × ℕ} (hb : a.2 ≤ b.2) (hc : a.2 ≤ c.2) :
    angLt a b c ↔ 0 < crossZ a b c := by
  unfold angLt crossZ
  have hb' : ((b.2 - a.2 : ℕ) : ℤ) = (b.2 : ℤ) - (a.2 : ℤ) := Nat.cast_sub hb
  have hc' : ((c.2 - a.2 : ℕ) : ℤ) = (c.2 : ℤ) - (a.2 : ℤ) := Nat.cast_sub hc
  constructor
  · intro h
    have hz : ((c.1 * (b.2 - a.2) + a.1 * (c.2 - a.2) : ℕ) : ℤ) <
        ((b.1 * (c.2 - a.2) + a.1 * (b.2 - a.2) : ℕ) : ℤ) := by exact_mod_cast h
    push_cast [hb', hc'] at hz
    linarith
  · intro h
    have hz : ((c.1 * (b.2 - a.2) + a.1 * (c.2 - a.2) : ℕ) : ℤ) <
        ((b.1 * (c.2 - a.2) + a.1 * (b.2 - a.2) : ℕ) : ℤ) := by
      push_cast [hb', hc']
      linarith
    exact_mod_cast hz

lemma angLt_trans {a b c d : ℕ × ℕ}
    (hb : lexLt a b = true) (hc : lexLt a c = true) (hd : lexLt a d = true)
    (h1 : angLt a b c) (h2 : angLt a c d) : angLt a b d := by
  rw [lexLt_iff] at hb hc hd
  have hble : a.2 ≤ b.2 := by omega
  have hcle : a.2 ≤ c.2 := by omega
  have hdle : a.2 ≤ d.2 := by omega
  rw [angLt_iff_crossZ_pos hble hcle] at h1
  rw [angLt_iff_crossZ_pos hcle hdle] at h2
  rw [angLt_iff_crossZ_pos hble hdle]
  unfold crossZ at h1 h2 ⊢
  set bx : ℤ := (b.1 : ℤ) - (a.1 : ℤ)
  set by_ : ℤ := (b.2 : ℤ) - (a.2 : ℤ)
  set cx : ℤ := (c.1 : ℤ) - (a.1 : ℤ)
  set cy : ℤ := (c.2 : ℤ) - (a.2 : ℤ)
  set dx : ℤ := (d.1 : ℤ) - (a.1 : ℤ)
  set dy : ℤ := (d.2 : ℤ) - (a.2 : ℤ)
  have hby : 0 ≤ by_ := by omega
  have hcy : 0 ≤ cy := by omega
  have hdy : 0 ≤ dy := by omega
  have hcy_pos : 0 < cy := by
    by_contra h0
    have hcy0 : cy = 0 := by omega
    have hcx_pos : 0 < cx := by
      rcases hc with hlt | ⟨heq, hlt⟩
      · omega
      · omega
    rw [hcy0] at h1
    nlinarith
  have hdy_pos : 0 < dy := by
    by_contra h0
    have hdy0 : dy = 0 := by omega
    have hdx_pos : 0 < dx := by
      rcases hd with hlt | ⟨heq, hlt⟩
      · omega
      · omega
    rw [hdy0] at h2
    nlinarith
  by_cases hby0 : by_ = 0
  · have hbx_pos : 0 < bx := by
      rcases hb with hlt | ⟨heq, hlt⟩
      · omega
      · omega
    rw [hby0]
    nlinarith
  · have hby_pos : 0 < by_ := by omega
    have hkey : cy * (bx * dy - dx * by_) =
        dy * (bx * cy - cx * by_) + by_ * (cx * dy - dx * cy) := by ring
    nlinarith

lemma crossZ_ne_zero_of_angLt {a b c : ℕ × ℕ} (hb : a.2 ≤ b.2) (hc : a.2 ≤ c.2)
    (h : angLt a b c ∨ angLt a c b) : crossZ a b c ≠ 0 := by
  rcases h with h1 | h2
  · have := (angLt_iff_crossZ_pos hb hc).mp h1
    omega
  · have := (angLt_iff_crossZ_pos hc hb).mp h2
    unfold crossZ at this ⊢
    omega

/-! ### Binary search tree checker for distinct ray angles from an anchor `a` -/

inductive AngTree where
  | leaf : AngTree
  | node : (ℕ × ℕ) → AngTree → AngTree → AngTree

def AngTree.mem (x : ℕ × ℕ) : AngTree → Prop
  | .leaf => False
  | .node p l r => x = p ∨ l.mem x ∨ r.mem x

def AngTree.Valid (a : ℕ × ℕ) : AngTree → Prop
  | .leaf => True
  | .node p l r =>
    lexLt a p = true ∧
    (∀ x, l.mem x → angLt a x p) ∧
    (∀ x, r.mem x → angLt a p x) ∧
    l.Valid a ∧ r.Valid a

/-- Insert `q` into `t` under strict angular order around `a`; returns `none` if `q` is
collinear with `a` and some point already in `t`. -/
def AngTree.insert (a q : ℕ × ℕ) : AngTree → Option AngTree
  | .leaf => some (.node q .leaf .leaf)
  | .node p l r =>
    let lhs := p.1 * (q.2 - a.2) + a.1 * (p.2 - a.2)
    let rhs := q.1 * (p.2 - a.2) + a.1 * (q.2 - a.2)
    if lhs < rhs then
      match l.insert a q with
      | some l' => some (.node p l' r)
      | none => none
    else if rhs < lhs then
      match r.insert a q with
      | some r' => some (.node p l r')
      | none => none
    else
      none

lemma AngTree.mem_insert {a q : ℕ × ℕ} {t t' : AngTree}
    (h : t.insert a q = some t') (x : ℕ × ℕ) :
    t'.mem x ↔ x = q ∨ t.mem x := by
  induction t generalizing t' with
  | leaf =>
    simp only [AngTree.insert, Option.some.injEq] at h
    subst h
    simp [AngTree.mem]
  | node p l r ihl ihr =>
    simp only [AngTree.insert] at h
    split_ifs at h with h1 h2
    · cases hl : l.insert a q with
      | none => rw [hl] at h; cases h
      | some l' =>
        rw [hl] at h
        simp only [Option.some.injEq] at h
        subst h
        simp only [AngTree.mem, ihl hl]
        tauto
    · cases hr : r.insert a q with
      | none => rw [hr] at h; cases h
      | some r' =>
        rw [hr] at h
        simp only [Option.some.injEq] at h
        subst h
        simp only [AngTree.mem, ihr hr]
        tauto

lemma AngTree.valid_insert {a q : ℕ × ℕ} {t t' : AngTree}
    (hq : lexLt a q = true) (hv : t.Valid a) (h : t.insert a q = some t') :
    t'.Valid a := by
  induction t generalizing t' with
  | leaf =>
    simp only [AngTree.insert, Option.some.injEq] at h
    subst h
    exact ⟨hq, fun _ hx => hx.elim, fun _ hx => hx.elim, trivial, trivial⟩
  | node p l r ihl ihr =>
    rcases hv with ⟨hp, hl_ang, hr_ang, hlv, hrv⟩
    simp only [AngTree.insert] at h
    split_ifs at h with h1 h2
    · cases hl : l.insert a q with
      | none => rw [hl] at h; cases h
      | some l' =>
        rw [hl] at h
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨hp, ?_, hr_ang, ihl hlv hl, hrv⟩
        intro x hx
        rcases (AngTree.mem_insert hl x).mp hx with rfl | hx'
        · exact h1
        · exact hl_ang x hx'
    · cases hr : r.insert a q with
      | none => rw [hr] at h; cases h
      | some r' =>
        rw [hr] at h
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨hp, hl_ang, ?_, hlv, ihr hrv hr⟩
        intro x hx
        rcases (AngTree.mem_insert hr x).mp hx with rfl | hx'
        · exact h2
        · exact hr_ang x hx'

lemma AngTree.mem_lexLt {a x : ℕ × ℕ} {t : AngTree} (hv : t.Valid a) (hx : t.mem x) :
    lexLt a x = true := by
  induction t with
  | leaf => exact hx.elim
  | node p l r ihl ihr =>
    rcases hv with ⟨hp, _, _, hlv, hrv⟩
    rcases hx with rfl | hxl | hxr
    · exact hp
    · exact ihl hlv hxl
    · exact ihr hrv hxr

lemma AngTree.insert_ang_ne {a q : ℕ × ℕ} {t t' : AngTree}
    (hq : lexLt a q = true) (hv : t.Valid a) (h : t.insert a q = some t') :
    ∀ x, t.mem x → angLt a q x ∨ angLt a x q := by
  induction t generalizing t' with
  | leaf => intro _ hx; exact hx.elim
  | node p l r ihl ihr =>
    rcases hv with ⟨hp, hl_ang, hr_ang, hlv, hrv⟩
    simp only [AngTree.insert] at h
    split_ifs at h with h1 h2
    · cases hl : l.insert a q with
      | none => rw [hl] at h; cases h
      | some l' =>
        intro x hx
        rcases hx with rfl | hxl | hxr
        · left; exact h1
        · exact ihl hlv hl x hxl
        · left; exact angLt_trans hq hp (AngTree.mem_lexLt hrv hxr) h1 (hr_ang x hxr)
    · cases hr : r.insert a q with
      | none => rw [hr] at h; cases h
      | some r' =>
        intro x hx
        rcases hx with rfl | hxl | hxr
        · right; exact h2
        · right; exact angLt_trans (AngTree.mem_lexLt hlv hxl) hp hq (hl_ang x hxl) h2
        · exact ihr hrv hr x hxr

/-- Insert all points of `rest` into `t` around anchor `a`. -/
def checkAnchorAux (a : ℕ × ℕ) (t : AngTree) : List (ℕ × ℕ) → Bool
  | [] => true
  | q :: qs =>
    match t.insert a q with
    | some t' => checkAnchorAux a t' qs
    | none => false

lemma checkAnchorAux_sound {a : ℕ × ℕ} {t : AngTree} {rest : List (ℕ × ℕ)}
    (hlex : ∀ q ∈ rest, lexLt a q = true)
    (hv : t.Valid a)
    (hchk : checkAnchorAux a t rest = true) :
    ∀ b ∈ rest, ∀ x, t.mem x → angLt a b x ∨ angLt a x b := by
  induction rest generalizing t with
  | nil => intro _ hb; cases hb
  | cons q qs ih =>
    simp only [checkAnchorAux] at hchk
    cases hins : t.insert a q with
    | none => rw [hins] at hchk; cases hchk
    | some t' =>
      rw [hins] at hchk
      have hq : lexLt a q = true := hlex q (List.mem_cons_self ..)
      have hv' : t'.Valid a := AngTree.valid_insert hq hv hins
      have hqs := ih (fun x hx => hlex x (List.mem_cons_of_mem _ hx)) hv' hchk
      intro b hb x hx
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact AngTree.insert_ang_ne hq hv hins x hx
      · exact hqs b hb' x ((AngTree.mem_insert hins x).mpr (Or.inr hx))

lemma checkAnchorAux_pairwise {a : ℕ × ℕ} {t : AngTree} {rest : List (ℕ × ℕ)}
    (hlex : ∀ q ∈ rest, lexLt a q = true)
    (hv : t.Valid a)
    (hchk : checkAnchorAux a t rest = true) :
    rest.Pairwise (fun u v => angLt a u v ∨ angLt a v u) := by
  induction rest generalizing t with
  | nil => exact List.Pairwise.nil
  | cons q qs ih =>
    simp only [checkAnchorAux] at hchk
    cases hins : t.insert a q with
    | none => rw [hins] at hchk; cases hchk
    | some t' =>
      rw [hins] at hchk
      have hq : lexLt a q = true := hlex q (List.mem_cons_self ..)
      have hv' : t'.Valid a := AngTree.valid_insert hq hv hins
      have hlex_qs : ∀ x ∈ qs, lexLt a x = true := fun x hx => hlex x (List.mem_cons_of_mem _ hx)
      refine List.Pairwise.cons ?_ (ih hlex_qs hv' hchk)
      intro b hb
      have hmem_q : t'.mem q := (AngTree.mem_insert hins q).mpr (Or.inl rfl)
      have hne := checkAnchorAux_sound hlex_qs hv' hchk b hb q hmem_q
      exact hne.symm

/-- Check that `L` is strictly sorted under `lexLt`. -/
def isLexSorted : List (ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => lexLt a b && isLexSorted (b :: rest)

lemma isLexSorted_pairwise {L : List (ℕ × ℕ)} (h : isLexSorted L = true) :
    L.Pairwise (fun a b => lexLt a b = true) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.Pairwise.cons (by simp) List.Pairwise.nil
    | cons b bs =>
      simp only [isLexSorted, Bool.and_eq_true] at h
      have hpw := ih h.2
      refine List.Pairwise.cons ?_ hpw
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact h.1
      · exact lexLt_trans h.1 (List.rel_of_pairwise_cons hpw hc')

/-- Check all anchors in `L`. -/
def checkAllAnchors : List (ℕ × ℕ) → Bool
  | [] => true
  | a :: rest => checkAnchorAux a .leaf rest && checkAllAnchors rest

/-- Full Boolean certificate checker for a `2 * N`-point no-three-in-line configuration on `[0, N)^2`. -/
def checkConfig (N : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  (L.length == 2 * N) &&
  L.all (fun p => p.1 < N && p.2 < N) &&
  isLexSorted L &&
  checkAllAnchors L

/-! ### Bridge from `checkConfig N L = true` to `Collinear ℝ` -/

lemma collinear_real_crossZ_zero {a b c : ℕ × ℕ}
    (hcol : Collinear ℝ ({((a.1 : ℝ), (a.2 : ℝ)), ((b.1 : ℝ), (b.2 : ℝ)),
      ((c.1 : ℝ), (c.2 : ℝ))} : Set (ℝ × ℝ))) :
    crossZ a b c = 0 := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨⟨x₀, y₀⟩, ⟨vx, vy⟩, hv⟩ := hcol
  obtain ⟨ta, hta⟩ := hv ((a.1 : ℝ), (a.2 : ℝ)) (by simp)
  obtain ⟨tb, htb⟩ := hv ((b.1 : ℝ), (b.2 : ℝ)) (by simp)
  obtain ⟨tc, htc⟩ := hv ((c.1 : ℝ), (c.2 : ℝ)) (by simp)
  simp only [Prod.smul_mk, smul_eq_mul, vadd_eq_add, Prod.mk_add_mk, Prod.mk.injEq] at hta htb htc
  have hreal : ((crossZ a b c : ℤ) : ℝ) = 0 := by
    unfold crossZ
    push_cast
    rw [hta.1, hta.2, htb.1, htb.2, htc.1, htc.2]
    ring
  exact_mod_cast hreal

lemma checkAllAnchors_crossZ_ne_zero {L : List (ℕ × ℕ)}
    (hlex : L.Pairwise (fun a b => lexLt a b = true))
    (hchk : checkAllAnchors L = true) :
    ∀ a b c, a ∈ L → b ∈ L → c ∈ L → a ≠ b → a ≠ c → b ≠ c → crossZ a b c ≠ 0 := by
  induction L with
  | nil => intro _ _ _ ha; cases ha
  | cons x rest ih =>
    simp only [checkAllAnchors, Bool.and_eq_true] at hchk
    have hx_lex : ∀ q ∈ rest, lexLt x q = true := fun q hq => List.rel_of_pairwise_cons hlex hq
    have hpw_rest : rest.Pairwise (fun a b => lexLt a b = true) := (List.pairwise_cons.mp hlex).2
    have hang_x : rest.Pairwise (fun u v => angLt x u v ∨ angLt x v u) :=
      checkAnchorAux_pairwise (t := .leaf) hx_lex trivial hchk.1
    have hrest_no3 := ih hpw_rest hchk.2
    have hpair_x : ∀ u v, u ∈ rest → v ∈ rest → u ≠ v → crossZ x u v ≠ 0 := by
      intro u v hu hv huv
      have hux : x.2 ≤ u.2 := by have := (lexLt_iff x u).mp (hx_lex u hu); omega
      have hvx : x.2 ≤ v.2 := by have := (lexLt_iff x v).mp (hx_lex v hv); omega
      have hrel : angLt x u v ∨ angLt x v u := by
        have : Std.Symm (fun u v => angLt x u v ∨ angLt x v u) := ⟨fun _ _ h => h.symm⟩
        exact hang_x.forall hu hv huv
      exact crossZ_ne_zero_of_angLt hux hvx hrel
    intro a b c ha hb hc hab hac hbc
    rcases List.mem_cons.mp ha with rfl | ha' <;>
    rcases List.mem_cons.mp hb with rfl | hb' <;>
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact (hab rfl).elim
    · exact (hab rfl).elim
    · exact (hac rfl).elim
    · exact hpair_x b c hb' hc' hbc
    · exact (hbc rfl).elim
    · intro hz
      apply hpair_x a c ha' hc' hac
      unfold crossZ at hz ⊢; linarith
    · intro hz
      apply hpair_x a b ha' hb' hab
      unfold crossZ at hz ⊢; linarith
    · exact hrest_no3 a b c ha' hb' hc' hab hac hbc

lemma checkConfig_sound {N : ℕ} {L : List (ℕ × ℕ)} (h : checkConfig N L = true) :
    L.toFinset.card = 2 * N ∧
    (∀ i ∈ L.toFinset, i.1 < N ∧ i.2 < N) ∧
    (∀ ⦃t : Finset (ℕ × ℕ)⦄, t ⊆ L.toFinset → t.card = 3 →
      ¬ Collinear ℝ ({r | ∃ i ∈ t, r = ((↑i.1 : ℝ), (↑i.2 : ℝ))} : Set (ℝ × ℝ))) := by
  simp only [checkConfig, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hlen, hbdd⟩, hsort⟩, hanc⟩ := h
  have hpw : L.Pairwise (fun a b => lexLt a b = true) := isLexSorted_pairwise hsort
  have hnodup : L.Nodup := hpw.imp fun h => lexLt_ne h
  refine ⟨?_, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hnodup, hlen]
  · intro i hi
    have hi' := hbdd i (List.mem_toFinset.mp hi)
    simpa using hi'
  · intro t ht hcard hcol
    rw [Finset.card_eq_three] at hcard
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hcard
    have ha : a ∈ L := List.mem_toFinset.mp (ht (by simp))
    have hb : b ∈ L := List.mem_toFinset.mp (ht (by simp))
    have hc : c ∈ L := List.mem_toFinset.mp (ht (by simp))
    have hset : ({r | ∃ i ∈ ({a, b, c} : Finset (ℕ × ℕ)), r = ((↑i.1 : ℝ), (↑i.2 : ℝ))} :
        Set (ℝ × ℝ)) =
        {((a.1 : ℝ), (a.2 : ℝ)), ((b.1 : ℝ), (b.2 : ℝ)), ((c.1 : ℝ), (c.2 : ℝ))} := by
      ext r
      simp [eq_comm]
    rw [hset] at hcol
    exact checkAllAnchors_crossZ_ne_zero hpw hanc a b c ha hb hc hab hac hbc
      (collinear_real_crossZ_zero hcol)

end Green72Verifier
