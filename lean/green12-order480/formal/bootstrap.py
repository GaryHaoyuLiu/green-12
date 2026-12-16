"""Bootstrap released mathlib and dependencies without a full git checkout."""
import json, subprocess, concurrent.futures
from pathlib import Path
tag="v4.30.0"
root=Path(__file__).resolve().parent
src=root/'mathlib4-4.30.0'
def get(name,repo,rev,path):
    if (path/'lakefile.lean').exists() or (path/'lakefile.toml').exists():return
    tar=root/(name+".tar.gz")
    subprocess.run(["curl","-fsSL","--retry","2","--max-time","120",f"https://codeload.github.com/{repo}/tar.gz/{rev}","-o",str(tar)],check=True)
    subprocess.run(["sha256sum", "-c", "--strict", "-"],input=next(x for x in (root/"dependencies.sha256").read_text().splitlines() if x.endswith("  "+tar.name))+"\n",cwd=root,text=True,check=True)
    path.mkdir(exist_ok=True,parents=True)
    subprocess.run(["tar","-xzf",str(tar),"--strip-components=1","-C",str(path)],check=True)
    print(name,rev,flush=True)
get('mathlib430','leanprover-community/mathlib4',tag,src)
depdir=src/'.lake/packages'
m=json.loads((src/'lake-manifest.json').read_text())
def setup(pkg):
    assert pkg['url'].startswith("https://github.com/")
    path=depdir/pkg['name']
    get(pkg['name'],pkg['url'].split("github.com/")[1],pkg['rev'],path)
    return dict(type='path',name=pkg['name'],scope=pkg['scope'],dir=str(path.relative_to(src)),
                manifestFile='lake-manifest.json',configFile=pkg['configFile'],inherited=pkg['inherited'])
with concurrent.futures.ThreadPoolExecutor(3) as ex:
    entries=list(ex.map(setup,m["packages"]))
(src/'overrides.json').write_text(json.dumps(dict(version=m["version"],packages=entries),indent=2))
