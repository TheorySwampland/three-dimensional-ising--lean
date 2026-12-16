module

public import UniqueCFT.Model.Loop.MixedOutside
public import UniqueCFT.Conformal.Curve.MixedExterior

/-! Removing the outer margin from one end while keeping the other
end as a mixed quantum and classical region. This permits separate
choices of outer margins for two measured ends. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Sweep Entropy.Pulse Entropy.PulseWord.Algebra Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Set Metric Filter

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {A L B P : Set ℂ}

theorem mixed_outside_for_mixed (hA : IsOpen A) (hL : IsOpen L)
    (hb : Bornology.IsBounded (A ∪ L)) (hc : Narrow.CurveCover (frontier L))
    (hAL : Disjoint A L) (hp : Bornology.IsBounded (B ∪ P))
    (hd : Disjoint (closure (A ∪ L)) (closure (B ∪ P)))
    (he : mixed hμ hR B P = (mixed hμ hR (closure (B ∪ P))ᶜ P).commutant)
    (x : ℝ) (hx : mutualInfo (vacuum R) (mixed hμ hR A L) (mixed hμ hR B P) < x) :
    ∃ Z V : Set ℂ, IsOpen Z ∧ Bornology.IsBounded Z ∧ closure (B ∪ P) ⊆ Z ∧
      Disjoint (closure (A ∪ L)) (closure Z) ∧ IsOpen V ∧ V ⊆ (closure Z)ᶜ ∧
      FiniteInfo (vacuum R) (mixed hμ hR A L) (mixed hμ hR V P).commutant ∧
      mutualInfo (vacuum R) (mixed hμ hR A L) (mixed hμ hR V P).commutant < x := by
  let M := planeNet (completedGround hμ hR).net
  let E := (closure (B ∪ P))ᶜ
  have hm := completed_local hμ hR
  have v := vacuum_information R
  have ho : IsOpen E := isClosed_closure.isOpen_compl
  have hn : E.Nonempty := Set.nonempty_compl.mpr hp.isCompact_closure.ne_univ
  have hi : closure (A ∪ L) ⊆ E := fun _ hz => disjoint_left.mp hd hz
  obtain ⟨W,hW,hw,ha,hne,hs,ht⟩ := Entropy.Isolated.open_exhaustion ho hn hb.isCompact_closure hi
  let S (n : ℕ) := mixed hμ hR (W n) P
  have hmono : Monotone S := fun _ _ hh => join_mono (hm.isotone (hW hh)) le_rfl
  have hsub (n : ℕ) : S n ≤ mixed hμ hR E P :=
    join_mono (hm.isotone (subset_closure.trans (ht n))) le_rfl
  have hgen (T : VonNeumannAlgebra (space R)) (hT : ∀ n, S n ≤ T) : mixed hμ hR E P ≤ T := by
    apply PulseWord.Algebra.join_le.mpr
    rw [← ha]
    exact ⟨Entropy.Isolated.planeNet_openLimit _ _ hW hw _
      (fun n => (le_join_left _ _).trans (hT n)),(le_join_right _ _).trans (hT 0)⟩
  have hj : join (M A) (M L) ≤ M (A ∪ L) :=
    PulseWord.Algebra.join_le.mpr ⟨hm.isotone subset_union_left,hm.isotone subset_union_right⟩
  have hf (n : ℕ) : FiniteInfo (vacuum R) (join (M A) (M L)) (S n).commutant :=
    (completed_exterior_finite hμ hR _ _ (hA.union hL) hb (hw n) (hne n) (hs n)).mono
      v.unit hj (anti (le_join_left _ _))
  have hy : join (M A) (M L) ≤ S 0 :=
    hj.trans ((hm.isotone (subset_closure.trans (hs 0))).trans (le_join_left _ _))
  have hg := diagonal_le hμ hR hL hc
  have hdg : Apart (diagonal hμ hR L) (diagonal hμ hR L) :=
    Planar.represent_apart _ (Planar.diagonal_apart μ L L)
  have hl := Entropy.Isolated.mixed_exterior_info_tendsto v
    (hm.matrix _ hA (hb.subset subset_union_left)) (hm.matrix _ hL (hb.subset subset_union_right))
    (hm.locality hAL) hdg hg hmono hsub hgen hy (hf 0)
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
    fun _ hw hz => hZ hz (subset_closure hw),(hf i).mono v.unit (join_mono le_rfl hg) le_rfl,hi'⟩

end UniqueCFT.GNS
end
