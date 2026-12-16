module

public import UniqueCFT.Entropy.Pulse.Cap
public import UniqueCFT.Entropy.Planar.Diagonal.Hull
public import UniqueCFT.Entropy.WordPurifies
import Mathlib.Tactic.Linarith

/-!
# Recovering a relative commutant along a moving family of windows

A fixed matrix factor lies in every late window. Compressing a
strong-star approximation to one diagonal matrix coefficient then
recovers the relative commutant. This supplies convergence from above
on the other side by finite-side purification.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter Topology TopologicalSpace
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F X P Q : VonNeumannAlgebra H} {Ω : H} {S Z : ℕ → VonNeumannAlgebra H}

theorem Chart.coefficient_fixed {m : ℕ} (e : Chart F m) {a : H →L[ℂ] H}
    (ha : a ∈ F.commutant) (i : Fin m) : e.coefficient a i i = a := by
  have he (j : Fin m) := VonNeumannAlgebra.mem_commutant_iff.mp ha _ (e.unit_mem j i)
  simp only [coefficient, he, mul_assoc, e.unit_mul, ite_true, ← Finset.mul_sum,
    e.sum_diag, mul_one]

theorem Chart.coefficient_tendsto {m : ℕ} (e : Chart F m)
    {a : H →L[ℂ] H} {b : ℕ → H →L[ℂ] H}
    (ht : ∀ v, Tendsto (fun n => b n v) atTop (𝓝 (a v))) (i j : Fin m) (v : H) :
    Tendsto (fun n => e.coefficient (b n) i j v) atTop (𝓝 (e.coefficient a i j v)) := by
  simp only [coefficient, sum_apply, mul_apply_eq_comp]
  exact tendsto_finsetSum _ fun k _ => ((e.unit k i).continuous.tendsto _).comp
    (ht (e.unit j k v))

/-- A remote tail leaves all bounded interior probes of the rail unchanged. -/
def Clears (X : VonNeumannAlgebra H) (Z : ℕ → VonNeumannAlgebra H) : Prop :=
  X ≤ limitHull (fun n => truncateRail X (Z n))

theorem Clears.inner (h : Clears X Z) (Ω : H) :
    Inner Ω (fun n => truncateRail X (Z n)) X :=
  limitHull.inner h (fun _ => truncateRail_le _ _) Ω

variable [SeparableSpace H]

theorem limitHull.relative (hx : X ≤ limitHull S) (hs : ∀ n, S n ≤ X)
    (hf : Factor F) (he : ∀ᶠ n in atTop, F ≤ S n) (Ω : H) :
    Inner Ω (fun n => truncateRail (S n) F) (truncateRail X F) := by
  classical
  obtain ⟨m,hm,⟨e₀⟩⟩ := hf
  let e : Chart F m := e₀
  let i : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  refine ⟨fun n => truncateRail_mono (hs n) _, ?_⟩
  intro a ha
  obtain ⟨b, _, hb, _, ht⟩ := limitHull.approx hx a ha.1
  let c (n : ℕ) := if F ≤ S n then e.coefficient (b n) i i else 0
  have hc : c =ᶠ[atTop] fun n => e.coefficient (b n) i i :=
    he.mono fun _ hn => ite_eq_left hn
  refine ⟨c, ?_, ?_, ?_⟩
  · intro n
    unfold c
    split
    · next hn => exact e.coefficient_mem hn (hb n) i i
    · exact zero_mem _
  · have hu := e.coefficient_tendsto (fun v => (ht v).1) i i Ω
    rw [e.coefficient_fixed ha.2] at hu
    exact hu.congr' (hc.symm.mono fun _ h => congrArg (fun X => X Ω) h)
  · have hu := e.coefficient_tendsto (b := fun n => star (b n)) (a := star a)
      (fun v => (ht v).2) i i Ω
    rw [e.coefficient_fixed (star_mem ha.2)] at hu
    apply hu.congr'
    filter_upwards [hc] with n hn
    rw [hn, e.coefficient_star]

theorem Clears.mutual_exterior (h : Clears X Z) (hΩ : ‖Ω‖ = 1) (hf : Factor F)
    (hfx : F ≤ X) (ha : ∀ᶠ n in atTop, Apart F (Z n)) :
    Tendsto (fun n => mutualInfo Ω F (join X.commutant (Z n))) atTop
      (𝓝 (mutualInfo Ω F X.commutant)) := by
  have hf' : Apart X.commutant F := anti hfx
  have he := ha.mono fun n hn => (show F ≤ truncateRail X (Z n) from le_meet.mpr ⟨hfx,hn⟩)
  have hi := limitHull.relative h (fun _ => truncateRail_le _ _) hf he Ω
  have hl := hi.mutual_tendsto hΩ hf
    (show Apart F (truncateRail X F) from Apart.symm (le_meet.mp le_rfl).2)
  have hc (Y : VonNeumannAlgebra H) : cap Y F = truncateRail Y.commutant F :=
    commutant_join _ _
  have ht := hf.purification hΩ hf'
  rw [hc, VonNeumannAlgebra.commutant_commutant] at ht
  rw [show mutualInfo Ω F X.commutant = 2 * factorEntropy Ω F -
    mutualInfo Ω F (truncateRail X F) by linarith only [ht]]
  refine (hl.const_sub _).congr' ?_
  filter_upwards [ha] with n hn
  have hr := hf.purification hΩ (hf'.join_left hn.symm)
  rw [hc, ← truncateRail_eq] at hr
  exact (eq_sub_of_add_eq hr).symm

/-- The testing side converges by taking a diagonal family of genuine
matrix factors, each inside the corresponding truncated window. -/
theorem Clears.charge_test (h : Clears X Z) (hr : Recovery Ω)
    (hw : ∀ n, Approximable (truncateRail X (Z n))) (hpq : P ≤ Q) (ha : Apart Q X) :
    Tendsto (fun n => chargeAt Ω P Q (truncateRail X (Z n))) atTop (𝓝 (chargeAt Ω P Q X)) := by
  obtain ⟨A, ha', hm⟩ := exists_matrices_of_limitHull hw (fun _ => truncateRail_le _ _) h
  have ht := Transfers.tendsto (hr.single hm) hm hpq ha
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun n => change_le (hm.factor n) (ha' n) _ _ _)
    (fun n => chargeAt_mono _ _ _ (truncateRail_le _ _))

end UniqueCFT.Entropy.PulseWord.Algebra
end
