"""mk_final.py : run gen.py on plan12.json, place files in final/PEqualNP/Outside with module names, write phaseB/tasks.txt, statements.txt and the closing check file"""
import json,os,subprocess,shutil
W=os.path.dirname(os.path.abspath(__file__))
subprocess.run(['python3',W+'/gen.py','12',W+'/plan12.json',W+'/gen12'],check=True)
out=W+'/final/PEqualNP/Outside'; os.makedirs(out,exist_ok=True)
st=json.load(open(W+'/gen12/statements.json'))
mods=[]
for nm,stmt in st:
    m=f"L_lib_22379_part_{nm}"; shutil.copy(f"{W}/gen12/part_{nm}.lean",f"{out}/{m}.lean"); mods.append(m)
shutil.copy(W+'/gen12/assembly.lean',out+'/L_lib_22379_assembly.lean')
plan=json.load(open(W+'/plan12.json'))
order=sorted(mods,key=lambda m:-plan['est'][m[len('L_lib_22379_part_'):]])
open(W+'/phaseB/tasks.txt','w').write('\n'.join(order+['L_lib_22379_assembly'])+'\n')
with open(W+'/statements.txt','w') as f:
    for nm,stmt in st: f.write(f"-- case {nm} ({len(stmt.encode())} bytes)\ntheorem PEqualNP.Outside.L_lib_22379_part_{nm} : {stmt}\n\n")
T=18446603901155902855
chk='\n'.join(f"import PEqualNP.Outside.L_lib_22379_part_{nm}" for nm,_ in st)+"\nimport PEqualNP.Outside.L_lib_22379_assembly\n\n"
chk+=f"theorem PEqualNP.Outside.L_lib_22379 : ¬ (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => ({T} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=\n  PEqualNP.Outside.L_lib_22379_assembly\n"+''.join(f"    PEqualNP.Outside.L_lib_22379_part_{nm}\n" for nm,_ in st)
open(out+'/L_lib_22379_check.lean','w').write(chk)
print(len(mods),'parts; statements bytes',os.path.getsize(W+'/statements.txt'),'; assembly bytes',os.path.getsize(out+'/L_lib_22379_assembly.lean'),'; largest part',max(os.path.getsize(f"{out}/{m}.lean") for m in mods))
