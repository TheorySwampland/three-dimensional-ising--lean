module

public import UniqueCFT.Observation.MaskMirrorMixture
public import UniqueCFT.Observation.MaskReadoutMirror
public import UniqueCFT.Observation.MaskSpaceJoint

/-! Reflection of the physical input and the two signed finite mixtures
in a single local subspace. The deterministic input has no deformation,
while every model signal carries the prescribed signed chart. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling

open MeasureTheory

variable {I T : Type*} {N M K R : ℕ} {s : Scale} {Δ : ℝ} {a : Fin 3}
    {b : Space} {p : ↥(grid N K)}
    {V : Submodule ℝ (WindowSignal N M p)}

/-- The undeformed input restricted to the local window, including its
constant strength in the same units as the model signals. -/
def RepresentsInput (N M R : ℕ) (p : Position) (σ : T → Index → ℝ)
    (A : T → WindowSignal N M p) : Prop :=
  ∀ t, ⇑(A t) =ᵐ[windowMeasure (width N p.1) M p.2] fun x => σ t (sampleSite R x)

theorem RepresentsInput.flip {σ : T → Index → ℝ} {A : T → V}
    (hA : RepresentsInput N M R p σ (fun t => (A t).val))
    (e : T → T) (he : ∀ t, σ (e t) = -σ t) (t : T) : A (e t) = -A t := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [hA (e t), hA t, Lp.coeFn_neg (A t).val] with x hx hy hz
  change (A (e t)).val x = (-(A t).val) x
  rw [hx, he, hz, Pi.neg_apply, Pi.neg_apply, hy]

theorem RepresentsInput.mirror {σ : T → Index → ℝ} {A : T → V}
    (hA : RepresentsInput N M R p σ (fun t => (A t).val))
    (hN : 0 < N) (hR : 0 < R) (hd : 4 * N ∣ R)
    (m : StableMirror V (reflect a (width N p.val.1) p.val.2)) (e : T → T)
    (he : ∀ t j, σ (e t) (mirrorIndex a (evenIndex (centerLabel N R p.val.1 p.val.2)) j) = σ t j)
    (t : T) : A (e t) = m.action (A t) := by
  apply m.action_twice.injective
  rw [m.action_twice]
  apply Subtype.ext
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving (A (e t)).val m.preserving).trans
    ((m.preserving.quasiMeasurePreserving.ae_eq_comp (hA (e t))).trans ?_)
  filter_upwards [hA t, ae_restrict_of_ae (ae_sampleSite_reflect hN hR hd a p.val.1 p.val.2)]
    with x hx hm
  simp only [Function.comp_apply, hx, hm, he]

variable {σ : I → Index → ℝ} {P Q : I → V}

/-- The two likelihood signals are exchanged by the same isometry that
acts on the undeformed input. -/
theorem RepresentsChart.mirror (hN : s.N = N) (hM : s.M = M)
    (hL : layerRadius K = s.L) (hsmall : s.h * s.L ≤ 1 / 8)
    (hR : 0 < R) (hd : 4 * N ∣ R) (hb : sqLength b = s.h ^ 2) (ha : flipAxis a b = -b)
    (hP : RepresentsChart N M R p Δ b σ (fun i => (P i).val))
    (hQ : RepresentsChart N M R p Δ (-b) σ (fun i => (Q i).val))
    (m : StableMirror V (reflect a (width N p.val.1) p.val.2)) (e : I → I)
    (he : ∀ i j, σ (e i) (mirrorIndex a (evenIndex (centerLabel N R p.val.1 p.val.2)) j) = σ i j)
    (i : I) : P (e i) = m.action (Q i) ∧ Q (e i) = m.action (P i) := by
  have hb' : sqLength (-b) = s.h ^ 2 := by
    simpa only [sqLength, neg_dotProduct, dotProduct_neg, neg_neg] using hb
  have ha' : flipAxis a (-b) = - -b := by rw [flipAxis_neg, ha]
  have hP' : RepresentsChart N M R p Δ (- -b) σ (fun j => (P j).val) := by rwa [neg_neg]
  exact ⟨Subtype.ext (RepresentsChart.exchange hN hM hL hsmall hR hd hb ha p hP hQ e he i),
    Subtype.ext (RepresentsChart.exchange hN hM hL hsmall hR hd hb' ha' p hQ hP' e he i)⟩

end UniqueCFT.Observation.Tiling
end
