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
import Green72.Data1
import Green72.Data2
import Green72.Data3
import Green72.Data4
import Green72.Data5
import Green72.Data6
import Green72.Data7
import Green72.Data8

@[expose] public section

namespace Green72

/-- We say a subset of $[N]^2$ is allowed for some $k$ if it contains no $k$ points
which lie on a common line. -/
structure AllowedSet (k : ℕ) (N : ℕ) (s : Finset (ℕ × ℕ)) : Prop where
  is_bounded : ∀ i ∈ s, i.1 < N ∧ i.2 < N
  not_collinear : ∀ ⦃t : Finset (ℕ × ℕ)⦄, t ⊆ s → t.card = k →
    ¬ Collinear ℝ ({r | ∃ i ∈ t, r = ((↑i.1 : ℝ), (↑i.2 : ℝ))} : Set (ℝ × ℝ))

/-- The maximal size of an allowed set -/
noncomputable def AllowedSetSize (k : ℕ) (N : ℕ) : ℕ :=
  sSup {r | ∃ s, r = s.card ∧ AllowedSet k N s}

/-- The proposition that the allowed-set size for $k$ and $N$ is $(k - 1) * N$. -/
def NoKInLineFor (k : ℕ) (N : ℕ) : Prop :=
  AllowedSetSize k N = (k - 1) * N

private lemma card_le_of_allowedSet {k N : ℕ} {s : Finset (ℕ × ℕ)} (hs : AllowedSet k N s) :
    s.card ≤ (k - 1) * N := by
  have key : ∀ x ∈ Finset.range N, (s.filter fun i => i.1 = x).card ≤ k - 1 := by
    intro x _
    by_contra hc
    obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (n := k)
      (s := s.filter fun i => i.1 = x) (by omega)
    refine hs.not_collinear (hts.trans (Finset.filter_subset _ _)) htc ?_
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨((x : ℝ), 0), (0, 1), ?_⟩
    rintro p ⟨i, hi, rfl⟩
    exact ⟨i.2, by simp [(Finset.mem_filter.mp (hts hi)).2]⟩
  calc s.card
      = ∑ x ∈ Finset.range N, (s.filter fun i => i.1 = x).card :=
        Finset.card_eq_sum_card_fiberwise fun i hi => Finset.mem_range.mpr (hs.is_bounded i hi).1
    _ ≤ ∑ _x ∈ Finset.range N, (k - 1) := Finset.sum_le_sum key
    _ = (k - 1) * N := by simp [mul_comm]

private lemma noKInLineFor_of_checkConfig {N : ℕ} {L : List (ℕ × ℕ)}
    (h : Green72Verifier.checkConfig N L = true) :
    NoKInLineFor 3 N := by
  obtain ⟨hcard, hbdd, hcol⟩ := Green72Verifier.checkConfig_sound h
  have hallow : AllowedSet 3 N L.toFinset := ⟨hbdd, hcol⟩
  unfold NoKInLineFor AllowedSetSize
  apply le_antisymm
  · refine csSup_le' ?_
    rintro r ⟨s, rfl, hs⟩
    exact card_le_of_allowedSet hs
  · refine le_csSup ?_ ?_
    · refine ⟨(3 - 1) * N, ?_⟩
      rintro r ⟨s, rfl, hs⟩
      exact card_le_of_allowedSet hs
    · exact ⟨L.toFinset, by simpa using hcard.symm, hallow⟩

/-- For $N \leq 60$, this has been verified with computers. -/
theorem no_three_in_line_le {N : ℕ} (hN : 3 ≤ N) (hN' : N ≤ 60) :
    NoKInLineFor 3 N := by
  interval_cases N
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg3
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg4
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg5
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg6
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg7
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg8
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg9
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg10
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg11
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg12
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg13
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg14
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg15
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg16
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg17
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg18
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg19
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg20
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg21
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg22
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg23
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg24
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg25
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg26
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg27
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg28
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg29
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg30
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg31
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg32
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg33
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg34
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg35
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg36
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg37
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg38
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg39
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg40
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg41
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg42
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg43
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg44
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg45
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg46
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg47
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg48
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg49
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg50
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg51
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg52
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg53
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg54
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg55
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg56
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg57
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg58
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg59
  · exact noKInLineFor_of_checkConfig Green72Verifier.check_cfg60

end Green72
