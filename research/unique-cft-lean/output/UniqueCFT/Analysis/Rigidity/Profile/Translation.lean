module

public import UniqueCFT.Analysis.Rigidity.Profile.Kernel
public import UniqueCFT.Analysis.Rigidity.Profile.Separation

/-! The kernel can be sampled along arbitrary moving grid points
in a separated configuration. This makes simultaneous translation
invariance independent of the rounding convention. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Filter
open scoped Topology

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {b : ℕ} {C : V ≃L[ℝ] V}

theorem Scheme.moving {δ : Gap ι} {f : Grid ι → V} {x : Point ι}
    (h : Scheme b δ C f) (hx : x ∈ δ.region) {u : ℕ → Grid ι}
    (hu : Tendsto (fun n => site b n (u n)) atTop (𝓝 x)) :
    Tendsto (fun n => normalized C f n (u n)) atTop (𝓝 (kernel b C f x)) := by
  have ht := (h.regular.joint hx []).comp (tendsto_id.prodMk hu)
  simpa only [kernel,Function.comp_def,id_eq,read,row,scaled,diff,List.length_nil,pow_zero,
    one_pow,one_smul,cell_site h.base] using ht

def translate {ι E : Type*} [Add E] (t : Fin 3 → E) (x : ι × Fin 3 → E) :
    ι × Fin 3 → E := fun i => t i.2 + x i

variable [Nontrivial ι] {f : Grid (ι × Fin 3) → V} {x : Config ι}

omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] in
theorem place_translate (t : Vector) (x : Config ι) (i : ι) :
    place (translate t x) i = t + place x i := rfl

theorem translate_separation (t : Vector) (x : Config ι) :
    (separation ι).val (translate t x) = (separation ι).val x := by
  refine le_antisymm (le_separation_iff.mpr fun i j hij => ?_)
    (le_separation_iff.mpr fun i j hij => ?_)
  · have ht := le_separation_iff (x := translate t x) |>.mp le_rfl i j hij
    rwa [place_translate,place_translate,dist_add_left] at ht
  rw [place_translate,place_translate,dist_add_left]
  exact le_separation_iff.mp le_rfl i j hij

theorem Scheme.translate_eq (h : Scheme b (separation ι) C f)
    (hf : ∀ t z, f (translate t z) = f z) (hx : x ∈ (separation ι).region)
    (t : Vector) :
    kernel b C f (translate t x) = kernel b C f x := by
  have hx' : translate t x ∈ (separation ι).region := by
    change 0 < (separation ι).val _
    rw [translate_separation]
    exact hx
  let u n := translate (cell b n t) (cell b n x)
  have hu : Tendsto (fun n => site b n (u n)) atTop (𝓝 (translate t x)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have hi := (tendsto_pi_nhds.mp (site_tendsto h.base t) i.2).add
      (tendsto_pi_nhds.mp (site_tendsto h.base x) i)
    simpa only [site,u,translate,Int.cast_add,add_div] using hi
  refine tendsto_nhds_unique (h.moving hx' hu) ((h.limit hx).congr fun n => ?_)
  simp only [normalized,u,hf]

end UniqueCFT.Rigidity.Profile
end
