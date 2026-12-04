import VerifyMatMult
open MatMult Lean.Grind
namespace Witness
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row (xs : Array Int) (i : Idx) : Int := xs[i.1.val*4+i.2.val]?.getD 0
def v0 := row #[0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0]
def v1 := row #[1,0,0,0,0,1,0,0,-1,0,0,0,0,-1,0,0]
def v2 := row #[-1,0,1,0,0,-1,0,1,0,0,0,0,0,0,0,0]
def v3 := row #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0]
def v4 := row #[1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0]
def v5 := row #[0,1,0,1,0,-1,0,-1,0,0,0,0,0,0,0,0]
def v6 := row #[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0]
def v7 := row #[1,0,0,0,-1,0,0,0,1,0,0,0,-1,0,0,0]
def v8 := row #[-1,-1,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0]
def v9 := row #[0,0,0,0,0,0,0,0,1,1,-1,-1,0,0,0,0]
def v10 := row #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0]
def v11 := row #[0,0,1,0,0,0,-1,0,0,0,1,0,0,0,-1,0]
def v12 := row #[0,0,0,0,0,0,1,1,0,0,0,0,-1,-1,0,0]
def v13 := row #[0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0]
def v14 := row #[0,1,0,0,0,-1,0,0,0,0,0,-1,0,0,0,1]
def v15 := row #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,-1]
def v16 := row #[0,0,0,0,0,0,0,0,0,0,1,0,0,0,-1,0]
def v17 := row #[0,0,1,1,0,0,0,0,0,0,1,1,0,0,0,0]
def v18 := row #[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0]
def v19 := row #[0,0,0,1,0,0,0,-1,0,0,0,1,0,0,0,-1]
def v20 := row #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1]
def v21 := row #[1,1,0,0,0,0,0,0,-1,-1,0,0,0,0,0,0]
def v22 := row #[0,0,0,0,0,1,0,-1,0,0,0,0,0,0,0,0]
def v23 := row #[-1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0]
def v24 := row #[1,1,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0]
def v25 := row #[-1,0,0,0,1,0,0,0,-1,0,0,0,1,0,0,0]
def v26 := row #[1,0,0,0,-1,0,0,0,-1,0,0,0,1,0,0,0]
def v27 := row #[0,0,1,0,0,0,0,0,0,0,-1,0,0,0,0,0]
def v28 := row #[0,0,0,0,0,0,0,0,0,1,0,-1,0,-1,0,1]
def v29 := row #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1]
def v30 := row #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,-1,-1]
def v31 := row #[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0]
def v32 := row #[0,0,0,-1,0,0,0,1,0,0,0,-1,0,0,0,1]
def v33 := row #[1,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0]
def v34 := row #[0,1,0,-1,0,-1,0,1,0,0,0,0,0,0,0,0]
def v35 := row #[0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0]
def v36 := row #[0,0,0,0,0,0,0,0,1,0,1,0,-1,0,-1,0]
def v37 := row #[0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0]
def v38 := row #[0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,-1]
def v39 := row #[0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0]
def v40 := row #[0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0]
def v41 := row #[-1,0,-1,0,1,0,1,0,0,0,0,0,0,0,0,0]
def v42 := row #[0,0,1,0,0,0,-1,0,0,0,-1,0,0,0,1,0]
def v43 := row #[1,0,0,0,-1,0,0,0,0,0,1,0,0,0,-1,0]
def v44 := row #[0,0,1,1,0,0,0,0,-1,-1,0,0,0,0,0,0]
def v45 := row #[0,0,0,0,0,0,0,1,0,0,0,0,0,-1,0,0]
def v46 := row #[0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0]
def v47 := row #[-1,0,0,0,1,0,0,0,0,0,1,0,0,0,-1,0]
def v48 := row #[0,0,1,0,0,0,0,0,-1,0,0,0,0,0,0,0]
def v49 := row #[0,0,0,1,0,0,0,-1,0,1,0,0,0,-1,0,0]
def v50 := row #[0,0,0,0,1,1,0,0,0,0,0,0,0,0,-1,-1]
def v51 := row #[1,0,0,0,0,1,0,0,1,0,0,0,0,1,0,0]
def v52 := row #[1,0,-1,0,0,1,0,-1,0,0,0,0,0,0,0,0]
def v53 := row #[0,0,0,0,0,0,0,0,-1,0,0,0,0,-1,0,0]
def v54 := row #[0,1,0,0,0,-1,0,0,0,0,0,1,0,0,0,-1]
def v55 := row #[0,0,-1,0,0,0,0,0,1,0,0,0,0,0,0,0]
def v56 := row #[0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0]
def v57 := row #[0,0,1,0,0,0,0,1,0,0,-1,0,0,0,0,-1]
def v58 := row #[0,0,0,0,0,0,0,0,-1,0,1,0,0,-1,0,1]
def v59 := row #[1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0]
def v60 := row #[-1,-1,0,0,0,0,0,0,-1,-1,0,0,0,0,0,0]
def v61 := row #[0,0,0,1,0,0,0,-1,0,0,0,-1,0,0,0,1]
def v62 := row #[0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0]
def v63 := row #[0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0]
def v64 := row #[0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0]
def v65 := row #[0,0,0,0,0,0,0,0,0,1,0,1,0,-1,0,-1]
def v66 := row #[0,1,0,0,0,-1,0,0,0,1,0,0,0,-1,0,0]
def v67 := row #[0,0,0,0,1,1,1,1,0,0,0,0,0,0,0,0]
def v68 := row #[0,0,1,1,0,0,0,0,0,0,-1,-1,0,0,0,0]
def v69 := row #[0,0,0,0,0,0,0,0,0,0,-1,0,0,0,1,0]
def v70 := row #[0,0,1,0,0,0,0,1,-1,0,0,0,0,-1,0,0]
def v71 := row #[1,0,0,0,0,1,0,0,0,0,-1,0,0,0,0,-1]
def v72 := row #[0,0,-1,0,0,0,0,-1,-1,0,0,0,0,-1,0,0]
def v73 := row #[0,0,1,0,0,0,0,1,0,0,1,0,0,0,0,1]
def v74 := row #[0,0,0,0,0,0,0,0,1,0,-1,0,0,1,0,-1]
def v75 := row #[0,0,0,0,0,1,0,0,0,0,0,0,0,-1,0,0]
def v76 := row #[1,0,-1,0,-1,0,1,0,0,0,0,0,0,0,0,0]
def v77 := row #[0,0,0,0,1,1,0,0,0,0,0,0,-1,-1,0,0]
def v78 := row #[1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0]
def v79 := row #[0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0]
def v80 := row #[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,-1]
def v81 := row #[0,0,0,0,0,0,0,0,1,0,-1,0,-1,0,1,0]
def v82 := row #[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1]
def v83 := row #[0,0,0,0,0,0,0,0,-1,0,-1,0,1,0,1,0]
def v84 := row #[0,0,0,0,0,0,0,0,1,0,1,0,0,1,0,1]
def v85 := row #[0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1]
def v86 := row #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,-1]
def v87 := row #[0,0,0,0,0,0,1,1,0,0,0,0,0,0,-1,-1]
def v88 := row #[0,0,0,0,0,0,0,0,-1,0,-1,0,0,0,0,0]
def v89 := row #[0,0,0,0,0,0,0,0,-1,-1,-1,-1,0,0,0,0]
def v90 := row #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1]
def v91 := row #[0,0,0,0,0,-1,0,-1,0,0,0,0,0,0,0,0]
def v92 := row #[0,0,0,0,1,1,-1,-1,0,0,0,0,0,0,0,0]
def v93 := row #[0,0,0,0,0,0,0,0,1,0,-1,0,0,0,0,0]
def v94 := row #[0,0,0,0,0,0,0,0,0,1,0,0,0,-1,0,0]
def v95 := row #[0,0,0,0,0,0,-1,-1,0,0,0,0,0,0,-1,-1]
def v96 := row #[1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,0]
def v97 := row #[1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0]
def v98 := row #[0,0,0,1,0,0,0,-1,0,0,0,0,0,0,0,0]
def v99 := row #[0,0,0,0,1,1,0,0,0,0,0,0,1,1,0,0]
def v100 := row #[0,1,0,0,0,-1,0,0,0,-1,0,0,0,1,0,0]
def v101 := row #[0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0]
def v102 := row #[1,0,1,0,-1,0,-1,0,0,0,0,0,0,0,0,0]
def v103 := row #[0,0,0,0,0,-1,0,0,0,0,0,0,0,-1,0,0]
def v104 := row #[1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0]
def scheme : List Term := [(v0,v1,v2),
(v3,v4,v5),
(v6,v7,v8),
(v9,v10,v11),
(v12,v13,v14),
(v15,v16,v17),
(v18,v19,v20),
(v21,v22,v23),
(v24,v6,v25),
(v26,v24,v6),
(v27,v28,v29),
(v30,v31,v32),
(v33,v34,v35),
(v36,v37,v38),
(v39,v40,v41),
(v42,v9,v10),
(v43,v44,v45),
(v44,v46,v47),
(v48,v49,v50),
(v51,v52,v53),
(v54,v12,v55),
(v56,v57,v58),
(v22,v59,v60),
(v61,v30,v62),
(v63,v64,v65),
(v31,v66,v67),
(v68,v15,v69),
(v70,v71,v72),
(v73,v74,v0),
(v65,v63,v64),
(v75,v76,v39),
(v77,v78,v79),
(v80,v81,v37),
(v45,v43,v44),
(v37,v82,v83),
(v84,v85,v73),
(v86,v87,v88),
(v10,v11,v89),
(v16,v68,v90),
(v59,v21,v91),
(v92,v18,v66),
(v87,v93,v86),
(v93,v94,v95),
(v96,v97,v51),
(v78,v98,v99),
(v100,v92,v101),
(v102,v39,v103),
(v5,v3,v4),
(v79,v77,v104)]
theorem size : scheme.length = 49 := rfl
private theorem cases4 (x : Fin 4) : x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by omega
theorem block00 : checkBlock scheme (0,0) = true := by decide +kernel
theorem block01 : checkBlock scheme (0,1) = true := by decide +kernel
theorem block02 : checkBlock scheme (0,2) = true := by decide +kernel
theorem block03 : checkBlock scheme (0,3) = true := by decide +kernel
theorem block10 : checkBlock scheme (1,0) = true := by decide +kernel
theorem block11 : checkBlock scheme (1,1) = true := by decide +kernel
theorem block12 : checkBlock scheme (1,2) = true := by decide +kernel
theorem block13 : checkBlock scheme (1,3) = true := by decide +kernel
theorem block20 : checkBlock scheme (2,0) = true := by decide +kernel
theorem block21 : checkBlock scheme (2,1) = true := by decide +kernel
theorem block22 : checkBlock scheme (2,2) = true := by decide +kernel
theorem block23 : checkBlock scheme (2,3) = true := by decide +kernel
theorem block30 : checkBlock scheme (3,0) = true := by decide +kernel
theorem block31 : checkBlock scheme (3,1) = true := by decide +kernel
theorem block32 : checkBlock scheme (3,2) = true := by decide +kernel
theorem block33 : checkBlock scheme (3,3) = true := by decide +kernel
theorem certificate {R : Type u} [Ring R] (A B : Matrix R) (o : Idx) :
    program scheme A B o = product A B o := by
  rw [program_eq_execute]
  apply universal
  intro i j ⟨r,c⟩
  rcases cases4 r with h|h|h|h <;> subst r <;>
    rcases cases4 c with h|h|h|h <;> subst c
  · exact block_sound scheme _ block00 i j
  · exact block_sound scheme _ block01 i j
  · exact block_sound scheme _ block02 i j
  · exact block_sound scheme _ block03 i j
  · exact block_sound scheme _ block10 i j
  · exact block_sound scheme _ block11 i j
  · exact block_sound scheme _ block12 i j
  · exact block_sound scheme _ block13 i j
  · exact block_sound scheme _ block20 i j
  · exact block_sound scheme _ block21 i j
  · exact block_sound scheme _ block22 i j
  · exact block_sound scheme _ block23 i j
  · exact block_sound scheme _ block30 i j
  · exact block_sound scheme _ block31 i j
  · exact block_sound scheme _ block32 i j
  · exact block_sound scheme _ block33 i j
#print axioms certificate
end Witness
