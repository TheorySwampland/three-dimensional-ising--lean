module

public import UniqueCFT.Conformal.Modular.Table.Jump
public import UniqueCFT.Geometry.Pulse.NotchPerturb
public import UniqueCFT.Entropy.Pulse.FlatTube
public import UniqueCFT.Entropy.Notch.Seam
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic.Linarith

/-! Select a good rectangular opening. The common motion is applied
only after the ordinary planar right intersection has been identified. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse Set PulseWord.Algebra UniqueCFT.Modular.Table

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {N : Net H} {T : Translation H}

theorem plane_dual_recovery (ho : Notch.Outer M)
    {U : ℝ → Set ℂ} {r : ℝ} (hr : RightRegular (fun t => M (U t)) r)
    (hb : Bornology.IsBounded (U r)) (hn : (U r).Nonempty)
    (hi : ∀ t > r, IsOpen (U t) ∧ closure (U r) ⊆ U t) :
    (M (U r)).commutant ≤ M (closure (U r))ᶜ := by
  have hh : (M (closure (U r))ᶜ).commutant ≤ M (U r) := by
    apply hr.2
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨h₁,h₂⟩ := hi t ht
    exact ho hb h₁ (hn.mono (subset_closure.trans h₂)) h₂
  exact (anti hh).trans_eq (VonNeumannAlgebra.commutant_commutant _)

theorem plane_dual_translate (hT : T.Covariant N.alg)
    {A B : Set ℂ} {d : ℂ} (ha : IsOpen A) (hb : IsOpen B) (he : (fun z => z+d) ⁻¹' A = B)
    (hd : (planeNet N A).commutant ≤ planeNet N (closure A)ᶜ) :
    (planeNet N B).commutant ≤ planeNet N (closure B)ᶜ := by
  exact plane_dual_of_shift hT (d := -d) hb ha (by
    rw [← he]; ext z; simp) hd

variable [TopologicalSpace.SeparableSpace H] {a L β : ℝ}
    {i j : Rails a L} {w : NotchInterval i j β}

theorem exists_regular_notch (ho : Notch.Outer (planeNet N)) (hT : T.Covariant N.alg)
    (s : NotchScale w) : ∃ o : NotchBox s, (planeNet N o.core).commutant ≤
      planeNet N (closure o.core)ᶜ := by
  have hm := (planeNet_monotone N).comp s.raw_mono
  obtain ⟨t,he,ht⟩ := ((countable_jump hm).dense_compl ℝ).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.mpr (mul_pos s.positive w.positive))
  let o : NotchBox s := ⟨t,ht.1,ht.2⟩
  refine ⟨o,plane_dual_translate hT (s.raw_open t) o.core_open o.preimage_rawCore ?_⟩
  have hn : (s.rawCore t).Nonempty := by
    obtain ⟨z,hz⟩ := o.core_exists
    rw [← o.preimage_rawCore] at hz
    exact ⟨_,hz⟩
  exact plane_dual_recovery (U := s.rawCore) ho (of_not_not he) (s.raw_bounded t) hn
    (fun r h => ⟨s.raw_open r,s.raw_strict h⟩)

end UniqueCFT.Entropy.Pulse
end
