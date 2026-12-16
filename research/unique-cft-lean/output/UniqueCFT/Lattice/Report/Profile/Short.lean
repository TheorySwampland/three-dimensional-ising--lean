module

public import UniqueCFT.Lattice.Report.Profile.NearEstimate
public import UniqueCFT.Lattice.Report.Profile.NearWindow

/-! Short-distance expansion for the actual marked lattice tables.
The same finite set of levels suffices for every separated compact
set and every tuple of test vectors. It may be enlarged arbitrarily. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D Arc Null Rigidity.Profile Filter Set
open Arc.Far (Sample Spectrum)
open Rigidity.Profile.Short (Nodes gapGrid back fixed free binary difference scale level zone)
open scoped TensorProduct

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000

variable {B H Y : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup H] [Module ℝ H]
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {V : Option ι → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)]
    {b : ℕ} {L : Local B Y →ₗ[B] Mark B H} {D : Mark B H →ₗ[ℝ] Z}
    {A : ∀ j, V j ≃L[ℝ] V j} {J : ∀ j, V j →ₗ[ℝ] Local B Y}
    {E : ℝ → Type} [∀ e, AddCommGroup (E e)] [∀ e, Module ℝ (E e)]
    {U : ∀ e, Local B Y →ₗ[B] Mark B (E e)}
    {M : ∀ e, Mark B (E e) →ₗ[B] Local B Y}

variable {W : ℝ → ι → Type} [∀ e i, NormedAddCommGroup (W e i)] [∀ e i, NormedSpace ℝ (W e i)]
    [∀ e i, FiniteDimensional ℝ (W e i)] [∀ e i, CompleteSpace (W e i)]
    {X : ∀ e i, W e i ≃L[ℝ] W e i}
    {P : ∀ e i, W e i →ₗ[ℝ] Local B Y}

variable [FiniteDimensional ℝ Z] [Fintype Y] {c : Null.Base B}
    {w : Radial.Weight} {a : Y} {q : B ⊗[ℝ] Radial.Space Y}

theorem short_expansion
    (i : ι) {π : ∀ e, Mark B (E e) →ₗ[ℝ] W e i}
    (hK : Scheme (V := ContinuousMultilinearMap ℝ V Z) b (separation (Option ι))
      (manyCoupling A (.refl ℝ Z)) (fun z => many L D J z))
    (hT : ∀ e, Scheme (V := ContinuousMultilinearMap ℝ (W e) Z) b (separation ι)
      (manyCoupling (X e) (.refl ℝ Z)) (fun z => many L D (P e) z))
    (hG : ∀ e, Scheme (V := V (some i) →L[ℝ] V none →L[ℝ] W e i) b
      (Rigidity.Profile.radial (Fin 3)) (coupling (A (some i)) (A none) (X e i))
      (table (U e) (π e) (J (some i)) (J none)))
    (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ X ∈ Resampling.extended c w a q, L X = 0)
    (hq : Resampling.RegularEnergy w a q)
    (hs : Spectrum (E := fun e => Mark B (E e)) c w a q U M)
    (hU : let _ := localTopology Y; ∀ e, ScalarRead (U e))
    (hm : ∀ e x, P e i (π e x) = M e x) (m : ℕ) :
    ∃ F : Finset ℝ, ∀ T : Finset ℝ, F ⊆ T →
      ∀ S : Set (Config ι), IsCompact S → S ⊆ (separation ι).region →
      ∀ (v : ∀ j, V j) (u : ∀ e j, W e j),
      (∀ e j, j ≠ i → ∀ n, P e j (back (X e j) n (u e j)) = travel A J v n (some j)) →
      ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ x ∈ S, ∀ s : Vector, 0 < ‖s‖ → ‖s‖ < r →
        ‖(fixed hK v).value (extend x (place x i+s)) -
          ∑ e ∈ T, (free (hT e) (u e) i).value x
            ((binary (hG e) (v (some i)) (v none)).value s)‖ ≤ C*‖s‖^m := by
  obtain ⟨Q,hQ⟩ := near_uniform i hK.base hL hz hq hs hU D A J
  obtain ⟨R,hR⟩ := hQ (Q+m+1)
  refine ⟨R,fun T ht S hS hδ v u ha => ?_⟩
  obtain ⟨p,hp⟩ := hR T ht
  obtain ⟨C,hC,hc⟩ := hp v
  have hv : ∀ᶠ n : ℕ in atTop, ∀ j, ‖v j‖ ≤ (b:ℝ)^n :=
    eventually_all.mpr fun j => (tendsto_pow_atTop_atTop_of_one_lt
      (base_one hK.base)).eventually (eventually_ge_atTop (‖v j‖))
  let g := fun n z => remnant L D U M T i z (travel A J v n)
  have hw := near_window (Q := Q) (m := m) i hK.base hS hδ (Nat.le_succ p) g hC
    (hv.mono fun n hn z => hc n z hn)
  refine Short.finite_expansion (W := fun e => W e i) (fixed hK v)
    (fun e => free (hT e) (u e) i) (fun e => binary (hG e) (v (some i)) (v none))
    T hS hδ (Nat.succ_pos p) ?_
  obtain ⟨r,K,hr,hk,hg⟩ := hw
  refine ⟨r,K,hr,hk,?_⟩
  filter_upwards [hg] with j hj
  rw [near_difference i hK hT hG hm v u ha]
  exact hj

end UniqueCFT.Report.Profile
end
