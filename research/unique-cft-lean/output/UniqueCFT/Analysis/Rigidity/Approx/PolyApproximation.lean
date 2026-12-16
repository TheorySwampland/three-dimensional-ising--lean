module

public import UniqueCFT.Analysis.Rigidity.Approx.PolyEquation
public import UniqueCFT.Analysis.Rigidity.Approx.PolyContact
import Mathlib.Tactic.Choose

/-! Simultaneous approximation of the distinguished divisor and
bounded-degree coordinate polynomials. Divisibility of the given
formal substitutions is preserved with all prescribed exponents.
Only approximation in one fewer variable is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries IsLocalRing Universal

variable {σ δ ι : Type} [Finite σ] [Finite δ] [Finite ι]

theorem poly_approximation (ih : Approximation σ) {n D : ℕ}
    {A : Polynomial (MvPowerSeries σ ℂ)} {P : δ → Polynomial (MvPowerSeries σ ℂ)}
    (hA : A.IsDistinguishedAt (maximalIdeal _)) (hn : A.natDegree = n) (hp : 0 < n)
    (hD : ∀ k, (P k).degree < D) (hP : ∀ k, constantCoeff (fromPoly (P k)) = 0)
    (g : ι → MvPowerSeries δ ℂ) (e t : ι → ℕ) (hg : ∀ i, Conv (g i))
    (hd : ∀ i, (fromPoly A)^(e i) ∣ (X none)^(t i) *
      subst (fun k => fromPoly (P k)) (g i)) (N : ℕ) :
    ∃ a : MvPowerSeries (Option σ) ℂ, ∃ p : δ → MvPowerSeries (Option σ) ℂ,
      Conv a ∧ (∀ k, Conv (p k)) ∧ constantCoeff a = 0 ∧ (∀ k, constantCoeff (p k) = 0) ∧
      Same N a (fromPoly A) ∧ (∀ k, Same N (p k) (fromPoly (P k))) ∧
      ∀ i, a^(e i) ∣ (X none)^(t i) * subst p (g i) := by
  choose F hF he using fun i => equations n D (e i) (t i) hP (hg i)
  let z := sample n D A P
  have hz : ∀ i, constantCoeff (z i) = 0 := sample_centered hA hn P D
  let H (j : Σ i, Fin (n * e i)) := F j.1 j.2
  have hr : ∀ j, subst z (H j) = 0 := by
    rintro ⟨i,j⟩
    refine (he i z hz).mp ?_ j
    simpa only [z,divisor_sample hA hn,test,part_sample hD] using hd i
  obtain ⟨u,hc,hu,hr',hs⟩ := ih H z (fun j => hF j.1 j.2) hz hr N
  let c := origin D P
  refine ⟨fromPoly (divisor u),fun k => fromPoly (part c u k),conv_divisor hc,
    conv_part c hc,divisor_centered hp hu,part_centered hP hu,?_,?_,?_⟩
  · simpa only [z,divisor_sample hA hn] using same_divisor hu hz hs
  · intro k
    simpa only [c,z,part_sample hD] using same_part c hu hz hs k
  intro i
  exact (he i u hu).mpr fun j => hr' ⟨i,j⟩

end UniqueCFT.Rigidity.Approx
end
