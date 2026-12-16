module

public import UniqueCFT.Model.Loop.Dual
public import UniqueCFT.Model.Loop.Diagonal
public import UniqueCFT.Lattice.Curve.Enclosure

/-! Exhaust the open exterior while retaining the original diagonal
record at every stage. The commutants then contain the admissible
outer approximants, even at a free boundary of the full region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Sweep Entropy.Pulse Entropy.PulseWord.Algebra Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Set Metric Filter

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {B P Y : Set ℂ}

theorem mixed_outside (hY : IsOpen Y) (hb : Bornology.IsBounded Y)
    (hp : Bornology.IsBounded (B ∪ P)) (hd : Disjoint (closure Y) (closure (B ∪ P)))
    (he : mixed hμ hR B P = (mixed hμ hR (closure (B ∪ P))ᶜ P).commutant)
    (x : ℝ) (hx : mutualInfo (vacuum R) (planeNet (completedGround hμ hR).net Y)
      (mixed hμ hR B P) < x) :
    ∃ Z V : Set ℂ, IsOpen Z ∧ Bornology.IsBounded Z ∧ closure (B ∪ P) ⊆ Z ∧
      Disjoint (closure Y) (closure Z) ∧ IsOpen V ∧ V ⊆ (closure Z)ᶜ ∧
      FiniteInfo (vacuum R) (planeNet (completedGround hμ hR).net Y)
        (mixed hμ hR V P).commutant ∧
      mutualInfo (vacuum R) (planeNet (completedGround hμ hR).net Y)
        (mixed hμ hR V P).commutant < x := by
  let M := planeNet (completedGround hμ hR).net
  let A := (closure (B ∪ P))ᶜ
  have hm := completed_local hμ hR
  have v := vacuum_information R
  have ho : IsOpen A := isClosed_closure.isOpen_compl
  have hn : A.Nonempty := Set.nonempty_compl.mpr hp.isCompact_closure.ne_univ
  have hi : closure Y ⊆ A := fun _ hz => disjoint_left.mp hd hz
  obtain ⟨W,hW,hw,ha,hne,hs,ht⟩ := Entropy.Isolated.open_exhaustion ho hn hb.isCompact_closure hi
  let S (n : ℕ) := mixed hμ hR (W n) P
  have hmono : Monotone S := fun _ _ hh => join_mono (hm.isotone (hW hh)) le_rfl
  have hsub (n : ℕ) : S n ≤ mixed hμ hR A P :=
    join_mono (hm.isotone (subset_closure.trans (ht n))) le_rfl
  have hgen (T : VonNeumannAlgebra (space R)) (hT : ∀ n, S n ≤ T) : mixed hμ hR A P ≤ T := by
    apply PulseWord.Algebra.join_le.mpr
    rw [← ha]
    exact ⟨Entropy.Isolated.planeNet_openLimit _ _ hW hw _
      (fun n => (le_join_left _ _).trans (hT n)),(le_join_right _ _).trans (hT 0)⟩
  have hf (n : ℕ) : FiniteInfo (vacuum R) (M Y) (S n).commutant :=
    (completed_exterior_finite hμ hR Y _ hY hb (hw n) (hne n) (hs n)).mono
      v.unit le_rfl (anti (le_join_left _ _))
  have hy : M Y ≤ S 0 := (hm.isotone (subset_closure.trans (hs 0))).trans (le_join_left _ _)
  have hl := Entropy.Isolated.exterior_info_tendsto v (hm.matrix _ hY hb)
    hmono hsub hgen hy (hf 0)
  rw [he] at hx
  obtain ⟨i,hi'⟩ := (hl.eventually_lt_const hx).exists
  have hB : closure (B ∪ P) ⊆ (closure (W i))ᶜ := fun _ hz hw => ht i hw hz
  obtain ⟨d,hd',hh⟩ := hp.isCompact_closure.exists_thickening_subset_open
    isClosed_closure.isOpen_compl hB
  rw [thickening_closure] at hh
  let Z := thickening (d/2) (B ∪ P)
  have hZ : closure Z ⊆ (closure (W i))ᶜ :=
    (thickening_inside hd' (half_lt_self hd') _).trans hh
  exact ⟨Z,W i,isOpen_thickening,hp.thickening,closure_subset_thickening (half_pos hd') _,
    disjoint_left.mpr fun _ h₁ h₂ => hZ h₂ (subset_closure (hs i h₁)),hw i,
    fun _ hw hz => hZ hz (subset_closure hw),hf i,hi'⟩

end UniqueCFT.GNS
end
