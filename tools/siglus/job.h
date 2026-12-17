#pragma once

#ifdef _WIN32
#include <windows.h>
#include <stdio.h>

// Store Python may launch a non-packaged child outside its Windows job.
// Join from within the host, before loading game data or reserving storage.
static int join_batch_job(void) {
    WCHAR name[128];
    DWORD length=GetEnvironmentVariableW(L"SIGLUS_BATCH_JOB",name,128);
    if (!length && GetLastError()==ERROR_ENVVAR_NOT_FOUND) return 1;
    if (!length || length>=128) return 0;
    HANDLE job=OpenJobObjectW(JOB_OBJECT_ASSIGN_PROCESS|JOB_OBJECT_QUERY,FALSE,name);
    if (!job) return 0;
    HANDLE self=GetCurrentProcess();
    BOOL member=FALSE;
    BOOL ok=IsProcessInJob(self,job,&member) && (member || AssignProcessToJobObject(job,self))
            && IsProcessInJob(self,job,&member) && member;
    CloseHandle(job);
    if (!ok) return 0;
    puts("batch job joined");
    fflush(stdout);
    return 1;
}
#endif
