"""Last step of the workflow. Reads the output of `lake env lean KTAxioms.lean` and prints one RESULT line.
Exit code 1 if a main theorem is missing, if an axiom other than the three standard ones is used (a proof with `sorry` uses `sorryAx`),
or if the number of answers differs from the number of `#print axioms` lines."""
import os, re, sys
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MAIN = """no_mode no_mode_circle no_mode_b no_master_mode hole_iff sphere_hole planar_hole negative_mass_hole sphere_zero_mode
sturm no_constant_mode no_constant_mode_torus no_constant_mode_circle static_mode static_mode_bolt static_mode_decay critical_unique critical_hole
no_vector_mode VectorMode.zero_of_pos VectorMode.zero_of_killing rotation_mode no_tensor_mode disc_limit no_dipole_mode""".split()
here = os.path.dirname(os.path.abspath(__file__))
text = " ".join(open(sys.argv[1], encoding="utf-8").read().split())
asked = [l for l in open(os.path.join(here, "KTAxioms.lean"), encoding="utf-8") if l.startswith("#print axioms")]
found = {m[0]: {a.strip() for a in m[1].split(",")} for m in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text)}
found.update({name: set() for name in re.findall(r"'([^']+)' does not depend on any axioms", text)})
bad = ["missing: " + t for t in MAIN if "Kottler." + t not in found]
bad += [f"{t} uses {', '.join(sorted(a - ALLOWED))}" for t, a in sorted(found.items()) if a - ALLOWED]
if len(found) != len(asked): bad.append(f"{len(asked)} theorems asked for, {len(found)} answers")
for b in bad: print(b)
print("RESULT LEAN " + (f"FAILED ({len(bad)} problems)" if bad else f"ALL PASSED: {len(found)} theorems, among them the {len(MAIN)} main ones, only the three standard axioms"))
sys.exit(1 if bad else 0)
